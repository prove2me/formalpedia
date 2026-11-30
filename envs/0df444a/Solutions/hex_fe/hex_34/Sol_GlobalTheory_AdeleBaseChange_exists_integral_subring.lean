-- Prove2me | solution 1 for GlobalTheory.AdeleBaseChange.exists_integral_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:03:29.051729+00:00
-- url     : https://prove2.me/submissions/e9e79225-5424-4127-98f4-7df82d0e26c0

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_58.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOrderFiniteAdeles
import Theorems.hex_3f.hex_27.Thm_GlobalTheory_AdeleBaseChange_isOpen_of_tmul_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_28.hex_6d.Thm_GlobalTheory_AdeleBaseChange_continuous_symm_finite
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral
import Theorems.hex_34.hex_10.Thm_GlobalTheory_AdeleBaseChange_exists_tensor_finiteAdele_equiv
import Theorems.hex_71.hex_06.Thm_GlobalTheory_AdeleCocompact_isCompact_integral
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_IntegralFinAdele_exists_nat_mul_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.AdeleBaseChange
namespace GlobalTheory.AdeleBaseChange
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    ∃ (R : Subring (Af F ⊗[F] E)) (ι : (Af F ⊗[F] E) ≃+* FiniteAdeleRing (𝓞 E) E), (∀ y, y ∈ R ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι y P) ≤ 1) ∧
      IsCompact (R : Set (Af F ⊗[F] E)) ∧ IsOpen (R : Set (Af F ⊗[F] E)) ∧ (∀ a ∈ R, sigR (Af F) σ a ∈ R) ∧
      ∀ a : Af F ⊗[F] E, ∃ N : ℕ, N ≠ 0 ∧ (N : Af F ⊗[F] E) * a ∈ R := by
  intro F E _ _ _ _ _ σ
  obtain ⟨ι, -, hι, -⟩ := exists_tensor_finiteAdele_equiv F E
  let I : Subring (FiniteAdeleRing (𝓞 E) E) :=
    { carrier := {a | ∀ v, a v ∈ v.adicCompletionIntegers E}
      mul_mem' := fun ha hb v => mul_mem (ha v) (hb v)
      one_mem' := fun v => one_mem _
      add_mem' := fun ha hb v => add_mem (ha v) (hb v)
      zero_mem' := fun v => zero_mem _
      neg_mem' := fun ha v => neg_mem (ha v) }
  let R : Subring (Af F ⊗[F] E) := I.comap ι.toRingHom
  have hR : ∀ y, y ∈ R ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι y P) ≤ 1 := fun y => Iff.rfl
  have hm : ∀ a : Af F, (∀ v, a v ∈ v.adicCompletionIntegers F) → ∀ x : 𝓞 E,
      a ⊗ₜ[F] (x : E) ∈ R := fun a ha x =>
    (hR _).2 ((hι _).1 (AddSubgroup.subset_closure ⟨a, ha, x, rfl⟩))
  refine ⟨R, ι, hR, ?_, isOpen_of_tmul_mem F E R.toAddSubgroup hm, fun y hy => ?_, fun a => ?_⟩
  · have h := (GlobalTheory.AdeleCocompact.isCompact_integral E).image (continuous_symm_finite F E ι hι)
    have e : (R : Set (Af F ⊗[F] E)) =
        ι.symm '' {a : FiniteAdeleRing (𝓞 E) E | ∀ v, a v ∈ v.adicCompletionIntegers E} := by
      ext y
      constructor
      · intro hy
        exact ⟨ι y, hy, ι.symm_apply_apply y⟩
      · rintro ⟨a, ha, rfl⟩
        exact (hR _).2 fun P => by rw [ι.apply_symm_apply]; exact ha P
    rw [e]
    exact h
  · have hy' := (hι y).2 ((hR y).1 hy)
    clear hy
    induction hy' using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, ha, x, rfl⟩ := hy
      exact hm a ha (RingOfIntegers.mapRingHom (σ : E →+* E) x)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  · obtain ⟨M, hM, h⟩ := GlobalTheory.IntegralFinAdele.exists_nat_mul_integral E (ι a)
    refine ⟨M, hM.ne', (hR _).2 fun P => ?_⟩
    rw [map_mul, map_natCast]
    exact h P
end GlobalTheory.AdeleBaseChange
