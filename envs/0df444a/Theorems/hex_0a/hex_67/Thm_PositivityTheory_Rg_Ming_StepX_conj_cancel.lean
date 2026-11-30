-- Prove2me | Theorems.hex_0a.hex_67.Thm_PositivityTheory_Rg_Ming_StepX_conj_cancel
-- name    : PositivityTheory.Rg.Ming.StepX.conj_cancel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:59:21.058609+00:00
-- url     : https://prove2.me/theorems/0a670432-1284-5319-81cf-fa29afabd03d
-- title:
--   Step X: conj cancel
-- statement:
--   The Step X construction uses the conj cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MemBallMSelf.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MemBallMSelf.lean#L18-L20

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_13.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MemBallMSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.StepX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}

theorem PositivityTheory.Rg.Ming.StepX.conj_cancel (h : GL (Fin n) k) (g : GL (Fin r) k) (x : Matrix (Fin n) (Fin r) k) :
    (h⁻¹ : GL (Fin n) k).val * (h.val * x * g.val) * (g⁻¹ : GL (Fin r) k).val = x := by sorry
