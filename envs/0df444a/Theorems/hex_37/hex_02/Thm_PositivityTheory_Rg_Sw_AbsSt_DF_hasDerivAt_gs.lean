-- Prove2me | Theorems.hex_37.hex_02.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_hasDerivAt_gs
-- name    : PositivityTheory.Rg.Sw.AbsSt.DF.hasDerivAt_gs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:12:18.941896+00:00
-- url     : https://prove2.me/theorems/370259c5-e5f8-5ea1-9ea7-28338ce3c1da
-- title:
--   DF: has Deriv At gs
-- statement:
--   The DF construction uses the has Deriv At gs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtPhi.lean#L18-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtPhi.lean#L18-L43

import Mathlib
import Definitions.hex_58.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GramXApply
import Definitions.hex_5a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.DF.hasDerivAt_gs (c : ℝ) (X : Fin n → ℝ) (y : Fin m → Fin n → ℂ) (h : ℝ) :
    HasDerivAt (fun s => gs c (scal (aH X s) y))
      (gs c (scal (aH X h) y) * (-(((c * ∑ a, ∑ j, 2 * X j * ‖scal (aH X h) y a j‖ ^ 2) : ℝ) : ℂ))) h := by sorry
