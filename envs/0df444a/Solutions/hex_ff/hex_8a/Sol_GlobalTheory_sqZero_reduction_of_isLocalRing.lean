-- Prove2me | solution 1 for GlobalTheory.sqZero_reduction_of_isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:30:46.744473+00:00
-- url     : https://prove2.me/submissions/7a60d7e0-e35c-4d54-86c5-77410db930e0

import Mathlib
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AwayToAwayRightEqOfComp
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Theorems.hex_72.hex_f8.Thm_GlobalTheory_SqZero_pow_eq_one_of_mem_redKer
import Theorems.hex_3a.hex_e1.Thm_GlobalTheory_SqZero_reduction_surjective
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id comp_one' IsTan fstD scaleD prodPts
  isTan_iff isLieComb_iff)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp epsR IsTangent IsLieComb IsLieBasis)
open TrivSqZeroExt (inl inr)
open GlobalTheory
open SqZero
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] (G : Over (Sp R))
    [GrpObj G] [IsCommMonObj G] [Smooth G.hom] :
    ∃ n : ℕ, ∀ (A : Type) [CommRing A] [Algebra R A] (J : Ideal A), J ^ 2 = ⊥ →
      Nonempty (Additive (redKer (R := R) G J) ≃+ (Fin n → J)) ∧
      (∀ y₀ : sp (R₀ := R) (A ⧸ J) ⟶ G, ∃ y : sp A ⟶ G, spMap (Ideal.Quotient.mkₐ R J) ≫ y = y₀) ∧
      ∀ k : ℕ, (∀ a ∈ J, k • a = 0) → ∀ y ∈ redKer (R := R) G J, y ^ k = 1 := by
  obtain ⟨n, v, hv⟩ := ReciprocityTheory.ChartRestriction.G.Chart.exists_isLieBasis G inferInstance
  refine ⟨n, fun A _ _ J hJ => ⟨⟨kerEquiv hv hJ⟩, fun y₀ => ?_, fun k hk y hy => pow_eq_one_of_mem_redKer hv hJ hk hy⟩⟩
  obtain ⟨y, hy⟩ := reduction_surjective hv hJ y₀
  exact ⟨y, by rw [← hy, ptsMap_apply]⟩
end GlobalTheory
