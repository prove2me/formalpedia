-- Prove2me | Theorems.hex_40.hex_1c.Thm_PositivityTheory_Rg_Ming_BallA_right_le
-- name    : PositivityTheory.Rg.Ming.BallA.right_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:02:49.799748+00:00
-- url     : https://prove2.me/theorems/401c7a65-3bfe-562a-a6e3-480a8a91fa6f
-- title:
--   Ball A: right le
-- statement:
--   The Ball A construction uses the right le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L115-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/IsCompactSupport.lean#L115-L123

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}

theorem PositivityTheory.Rg.Ming.BallA.right_le {m p q : ℕ} (y : Matrix (Fin m) (Fin p) k) (g : Matrix (Fin p) (Fin q) k)
    {γ : ValueGroupWithZero k} (hy : ∀ i j, valuation k (y i j) ≤ γ) (hg : ∀ i j, valuation k (g i j) ≤ 1) :
    ∀ i j, valuation k ((y * g) i j) ≤ γ := by sorry
