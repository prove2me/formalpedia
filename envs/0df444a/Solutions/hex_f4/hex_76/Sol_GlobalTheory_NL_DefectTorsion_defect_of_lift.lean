-- Prove2me | solution 1 for GlobalTheory.NL.DefectTorsion.defect_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:21:56.039526+00:00
-- url     : https://prove2.me/submissions/a86e964c-cf1e-42ba-b463-b9ec8bdef405

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_4f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrAAndNatural
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_cb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeGaloisTrivialModUniformizer
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fKsOntoUpToPow
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNOfMapMemSaturatedStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachIntegralComplexCocycleClassFiniteStatement
import Definitions.hex_4e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1fClassWachPairJumpsStatement
import Definitions.hex_9d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefectTorsionSecondCohomologyKernel
import Theorems.hex_a6.hex_ae.Thm_GlobalTheory_NL_DefectTorsion_aN_sat
import Theorems.hex_e2.hex_1b.Thm_GlobalTheory_NL_DefectTorsion_differential_one_mem_scaled_lattice
import Theorems.hex_26.hex_79.Thm_GlobalTheory_NL_DefectTorsion_map_smulA
import Theorems.hex_d7.hex_00.Thm_GlobalTheory_NL_DefectTorsion_mem_X_invN
import Theorems.hex_b8.hex_ad.Thm_GlobalTheory_NL_DefectTorsion_mem_Z1D
import Theorems.hex_5c.hex_ae.Thm_GlobalTheory_NL_DefectTorsion_mem_invN
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.DefectTorsion
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
theorem solution (M : ℕ) (hinj : Function.Injective (W.map ι))
    (hex : Function.Exact (W.map ι) (W.map π))
    (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) (h2 : p2 W T₁)
    (hφ : ∀ x ∈ W.N T₁, W.Q ^ M • W.φD T₁ x ∈ W.N T₁)
    (hQ : ∃ w : LetA O n, W.γA W.gam W.Q = w * W.Q ∧ w - 1 ∈ Ideal.span {W.X})
    (hl : ∀ (y₂ z₂ : W.DD T₂), y₂ ∈ invN W T₂ (W.Q ^ M) → z₂ ∈ aN W T₂ W.X → (y₂, z₂) ∈ W.divisibleCocycles T₂ →
      ∃ (k : ℕ) (y z : W.DD T₁), (y, z) ∈ W.divisibleCocycles T₁ ∧ y ∈ invN W T₁ (W.Q ^ M) ∧ z ∈ aN W T₁ W.X ∧
        W.map π y = (PD.p ^ k : ℕ) • y₂ ∧ W.map π z = (PD.p ^ k : ℕ) • z₂) :
    p2d W ι π M := by
  intro _ y₂ z₂ hy₂ hz₂ hyz₂ y₁ z₁ hy₁ hz₁ hπy₁ hπz₁
  subst hπy₁ hπz₁
  have mγ : ∀ {S S' : LocLat G Qp LL O} (f : LatHom S.L S'.L) (x : W.DD S),
      W.map f (W.γ S x) = W.γ S' (W.map f x) := fun f x => W.map_γ f W.gam x
  have mφ : ∀ {S S' : LocLat G Qp LL O} (f : LatHom S.L S'.L) (x : W.DD S),
      W.map f (W.φD S x) = W.φD S' (W.map f x) := fun f x => W.map_φ f x
  have hπd : W.map π ((W.γ T₁ y₁ - y₁) - (W.φD T₁ z₁ - z₁)) = 0 := by
    simp only [map_sub, mγ, mφ]
    exact (mem_Z1D W T₂ _ _).1 hyz₂
  obtain ⟨w, hw⟩ := (hex _).1 hπd
  have hdX := differential_one_mem_scaled_lattice W T₁ M h2 hφ hQ y₁ z₁ hy₁ hz₁
  rw [← hw, ← map_smulA] at hdX
  have hw0 := mem_X_invN W T₀ _ w (aN_sat W ι hsat _ hdX)
  obtain ⟨k, y, z, hyz, hy, hz, hπy, hπz⟩ := hl _ _ hy₂ hz₂ hyz₂
  have ey : W.map π ((PD.p ^ k : ℕ) • y₁ - y) = 0 := by rw [map_sub, map_nsmul, hπy, sub_self]
  have ez : W.map π ((PD.p ^ k : ℕ) • z₁ - z) = 0 := by rw [map_sub, map_nsmul, hπz, sub_self]
  obtain ⟨y₀, hy₀⟩ := (hex _).1 ey
  obtain ⟨z₀, hz₀⟩ := (hex _).1 ez
  have hy₀m : y₀ ∈ invN W T₀ (W.Q ^ M) := by
    rw [mem_invN]
    apply hsat
    rw [map_smulA, hy₀, smul_sub, smul_comm (W.Q ^ M) (PD.p ^ k : ℕ)]
    exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ ((mem_invN W T₁ _ _).1 hy₁))
      ((mem_invN W T₁ _ _).1 hy)
  have hz₀m : z₀ ∈ aN W T₀ W.X := by
    apply aN_sat W ι hsat
    rw [hz₀]
    exact Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _ hz₁) hz
  refine ⟨w, hw, hw0, k, y₀, hy₀m, z₀, hz₀m, ?_⟩
  apply hinj
  rw [map_smulA, hw, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  simp only [map_sub, mγ, mφ, hy₀, hz₀, map_nsmul]
  have hyz' := (mem_Z1D W T₁ y z).1 hyz
  have e3 : W.φD T₁ z = W.γ T₁ y - y + z := by
    rw [eq_comm, ← sub_eq_zero, ← hyz']
    abel
  rw [e3]
  simp only [smul_sub]
  abel
