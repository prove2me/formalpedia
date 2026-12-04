-- Prove2me | Theorems.hex_22.hex_ea.Thm_GlobalTheory_LogResCurv_mInt_lower_of_tail
-- name    : GlobalTheory.LogResCurv.mInt_lower_of_tail
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:54:51.67154+00:00
-- url     : https://prove2.me/theorems/22ea11f2-2447-5351-b2ca-403ad21363db
-- title:
--   Log Res Curv: m Int lower of tail
-- statement:
--   The Log Res Curv construction uses the m Int lower of tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySectionPullbackBound.lean#L89-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySectionPullbackBound.lean#L89-L110

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshPullbackHolomorphic
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotential
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResCurv
noncomputable section
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.LogResCurv.mInt_lower_of_tail [CompactSpace Y] [T2Space Y] (B : FinHolAtlas e Y) {Z : Set Y} {r : Y → ℝ} {Om : LocPot Y}
    (hB : IsBd B Z r Om) {K C : ℝ} (hK : 0 ≤ K) (hT : Tail B Z r Om K C) (Φ : Fin e → LocPot Y)
    (hΦ : ∀ i, IsPotential B (Φ i)) (hp : ∀ i, IsPsh B (Φ i)) (hl : ∀ i, ListForm B Z r Om K (Φ i))
    {g : Y → ℝ} (hg : Continuous g) (hb : ∀ x, x ∉ Z → -(K * Real.log (r x)) ≤ g x) :
    -(K * (C * Real.log (Real.exp 1) ^ (e + 1) / Real.exp 1)) ≤ mInt B Φ g := by sorry
