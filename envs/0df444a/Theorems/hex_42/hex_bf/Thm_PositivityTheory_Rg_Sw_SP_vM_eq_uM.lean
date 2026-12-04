-- Prove2me | Theorems.hex_42.hex_bf.Thm_PositivityTheory_Rg_Sw_SP_vM_eq_uM
-- name    : PositivityTheory.Rg.Sw.SP.vM_eq_uM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:25:43.234776+00:00
-- url     : https://prove2.me/theorems/42bf2f50-0630-57f1-8bf2-e4aa39375302
-- title:
--   SP: v M eq u M
-- statement:
--   The SP construction uses the v M eq u M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/SecOneConst.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/SecOneConst.lean#L18-L19

import Mathlib
import Definitions.hex_85.hex_a6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_CayDivOf
import Definitions.hex_fc.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_WROrdA
import Definitions.hex_b0.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_GaussM
import Definitions.hex_34.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_HermTranspose
import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_9c.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SecOneConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.SP.vM_eq_uM (s : ℂ) (y : E n) : vM s y = uM (-s) y := by sorry
