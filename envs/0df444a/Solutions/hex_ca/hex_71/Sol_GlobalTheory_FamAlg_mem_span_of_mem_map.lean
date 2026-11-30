-- Prove2me | solution 1 for GlobalTheory.FamAlg.mem_span_of_mem_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:55:00.721617+00:00
-- url     : https://prove2.me/submissions/83681c54-672f-4219-8d5c-5fa02dd8bd9d

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont
namespace GlobalTheory.FamAlg
theorem _root_.solution {σ R K : Type} [CommRing R] [CommRing K] (x : R →+* K)
    (J : Ideal (MvPolynomial σ R)) {F : MvPolynomial σ K} (hF : F ∈ J.map (map x)) :
    F ∈ Submodule.span K (map x '' (J : Set (MvPolynomial σ R))) := by
  refine Submodule.span_induction (fun G hG => Submodule.subset_span hG) (zero_mem _)
    (fun _ _ _ _ => add_mem) (fun a G _ hG => ?_) hF
  rw [smul_eq_mul]
  induction a using MvPolynomial.induction_on' with
  | add a b ha hb => rw [add_mul]; exact add_mem ha hb
  | monomial u c =>
    have : monomial u c = c • map x (monomial u 1) := by simp [smul_monomial]
    rw [this, smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => ?_) (fun s _ _ h1 => ?_) hG
    · rintro _ ⟨H, hH, rfl⟩
      exact Submodule.subset_span ⟨_, J.mul_mem_left (monomial u 1) hH, map_mul _ _ _⟩
    · rw [mul_add]; exact add_mem h1 h2
    · rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
end GlobalTheory.FamAlg
