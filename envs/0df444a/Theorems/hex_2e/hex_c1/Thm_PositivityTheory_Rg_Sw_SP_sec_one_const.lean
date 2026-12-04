-- Prove2me | Theorems.hex_2e.hex_c1.Thm_PositivityTheory_Rg_Sw_SP_sec_one_const
-- name    : PositivityTheory.Rg.Sw.SP.sec_one_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:25:40.177225+00:00
-- url     : https://prove2.me/theorems/2ec1912e-5c23-5e9c-b948-6cdec91fa464
-- title:
--   SP: sec one const
-- statement:
--   The SP construction uses the sec one const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/SecOneConst.lean#L21-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/MinorFormulas/SecOneConst.lean#L21-L55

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

theorem PositivityTheory.Rg.Sw.SP.sec_one_const (b : Bool) {c t : ℝ} (hc : 0 < c) (y : E n) :
    secN (fun _ : Fin m => b) c t 1 (herm y) =
      (((Real.pi : ℂ) / c) ^ n) ^ m * (if b then uM ((t / c : ℝ) : ℂ) y else vM ((t / c : ℝ) : ℂ) y).det ^ m := by sorry
