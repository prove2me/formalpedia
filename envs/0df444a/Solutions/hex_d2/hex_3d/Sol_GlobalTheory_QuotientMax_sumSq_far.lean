-- Prove2me | solution 1 for GlobalTheory.QuotientMax.sumSq_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:42:00.889413+00:00
-- url     : https://prove2.me/submissions/98a9007d-b532-4639-93b4-75514cf2b320

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_80.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_BigStatementPfB
import Definitions.hex_08.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_VanishAtSStatementPf
import Definitions.hex_8e.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfA
import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldPfC
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormQuotientThetaFlatAttainsSupOffCommonZeros
import Theorems.hex_7b.hex_c4.Thm_GlobalTheory_QuotientMax_sumSq_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_15.hex_42.Thm_Formalism_REAL_sumSq
import Theorems.hex_32.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_BigB_S_pos
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.QuotientMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (Xa : ArchInM X) (Fl : FlatM X Xa) (f : Frame X.Ψ r → ℂ)
namespace GlobalTheory.QuotientMax
theorem _root_.solution {U : Set (Frame X.Ψ r)} (hU : IsOpen U) (hxs : ∀ j, Fl.xs j ∈ U)
    (hsat : ∀ x ∈ U, ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ X.dom, x ∉ U →
      d * Real.exp (-(2 * Xa.c * Xa.ph x)) ≤ sumSq X Xa Fl x := by
  obtain ⟨K1, hK1⟩ := Fl.family_le_coords U hU hxs hsat
  obtain ⟨K3, hK3⟩ := Xa.p3
  refine ⟨(max K3 1 * max K1 1)⁻¹, by positivity, fun x hx hxU => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity), mul_assoc (max K3 1)]
  have h1 := (hK1 x hx hxU).trans
    (mul_le_mul_of_nonneg_right (le_max_left K1 1) (sumSq_nonneg X Xa Fl x))
  have h2 := (hK3 x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left K3 1) (BigB.S_pos X Xa hx).le)
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
end GlobalTheory.QuotientMax
