-- Prove2me | solution 1 for PositivityTheory.HtPt.Rf.evGen_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:50:01.713158+00:00
-- url     : https://prove2.me/submissions/37cd0776-7c10-4cf4-9edc-4ff65c96872f

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsCounitEqOneMulEqZeroOfIsNilpotent
import Definitions.hex_c2.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RfHopf
import Theorems.hex_10.hex_80.Thm_PositivityTheory_HtPt_Rf_exists_pt_of_gen
import Theorems.hex_da.hex_f4.Thm_PositivityTheory_HtPt_Rf_evGen_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open scoped TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rf
namespace PositivityTheory.HtPt.Rf
theorem _root_.solution {C R A : Type} [Field C] [IsAlgClosed C] [CharZero C] [CommRing R] [IsDomain R]
    [Algebra R C] [IsFractionRing R C] [IsIntegrallyClosed R] [CommRing A] [HopfAlgebra R A]
    [Module.Finite R A] {N : Type} [Fintype N] (pt : N → (A →ₐ[R] R)) (hpt : Function.Bijective pt) :
    Function.Bijective (evGen C pt) := by
  classical
  have inj : Function.Injective (algebraMap R C) := IsFractionRing.injective R C
  have key : ∀ χ : C ⊗[R] A →ₐ[C] C, ∃ x, ∀ b, χ b = evGen C pt b x := by
    intro χ
    obtain ⟨ψ, hψ⟩ := exists_pt_of_gen ((χ.restrictScalars R).comp Algebra.TensorProduct.includeRight)
    obtain ⟨x, rfl⟩ := hpt.2 ψ
    refine ⟨x, fun b => ?_⟩
    have h : χ = (Pi.evalAlgHom C (fun _ : N => C) x).comp (evGen C pt) := by
      apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      ext a
      show χ (1 ⊗ₜ a) = evGen C pt (1 ⊗ₜ a) x
      rw [evGen_tmul, one_mul]
      exact (hψ a).symm
    rw [h]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro b hb
    haveI : IsReduced (C ⊗[R] A) := GlobalTheory.isReduced_of_hopfAlgebra_of_isAlgClosed C _
    haveI : IsArtinianRing (C ⊗[R] A) := IsArtinianRing.of_finite C _
    apply (IsArtinianRing.equivPi (C ⊗[R] A)).injective
    rw [map_zero]
    funext m
    rw [IsArtinianRing.equivPi_apply]
    haveI := m.isMaximal
    letI : Field ((C ⊗[R] A) ⧸ m.asIdeal) := Ideal.Quotient.field _
    have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C) (K := (C ⊗[R] A) ⧸ m.asIdeal)
    let e := AlgEquiv.ofBijective (Algebra.ofId C ((C ⊗[R] A) ⧸ m.asIdeal)) bij
    obtain ⟨x, hx⟩ := key (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ C m.asIdeal))
    have h1 := hx b
    rw [hb] at h1
    have h2 : e.symm (Ideal.Quotient.mk m.asIdeal b) = 0 := h1
    have h3 := congrArg e h2
    rw [AlgEquiv.apply_symm_apply, map_zero] at h3
    exact h3
  · by_contra hns
    have hlt : LinearMap.range (evGen C pt).toLinearMap < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      apply hns
      exact LinearMap.range_eq_top.1 h
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    have hfE : ∀ b, f (evGen C pt b) = 0 := fun b => by
      have h : f (evGen C pt b) ∈ (LinearMap.range (evGen C pt).toLinearMap).map f := ⟨evGen C pt b, ⟨b, rfl⟩, rfl⟩
      rw [hf] at h
      exact (Submodule.mem_bot C).1 h
    let M : N → (C ⊗[R] A →* C) := fun x => ((Pi.evalAlgHom C (fun _ : N => C) x).comp (evGen C pt)).toRingHom.toMonoidHom
    have hM : ∀ x b, M x b = evGen C pt b x := fun _ _ => rfl
    have hMinj : Function.Injective M := by
      intro x y hxy
      apply hpt.1
      ext a
      apply inj
      have h := congrArg (fun g : C ⊗[R] A →* C => g (1 ⊗ₜ a)) hxy
      simp only [hM, evGen_tmul, one_mul] at h
      exact h
    have hli := (linearIndependent_monoidHom (C ⊗[R] A) C).comp M hMinj
    have hsingle : ∀ (x : N) (c : C), (Pi.single x c : N → C) = c • Pi.single x 1 := by
      intro x c
      ext j
      by_cases h : j = x
      · subst h; simp
      · simp [Pi.single_apply, h]
    have hc := Fintype.linearIndependent_iff.1 hli (fun x => f (Pi.single x 1)) (by
      funext b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply, hM]
      rw [← hfE b]
      conv_rhs => rw [← Finset.univ_sum_single (evGen C pt b)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsingle x (evGen C pt b x), map_smul, smul_eq_mul, mul_comm])
    apply hf0
    apply LinearMap.pi_ext
    intro x c
    rw [hsingle x c, map_smul, hc x, smul_zero]
    rfl
end PositivityTheory.HtPt.Rf
