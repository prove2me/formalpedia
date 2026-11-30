-- Prove2me | Theorems.hex_3b.hex_54.Thm_GroundTheory_PAdicHodge_truncEval_subst
-- name    : GroundTheory.PAdicHodge.truncEval_subst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:10:50.738309+00:00
-- url     : https://prove2.me/theorems/3b54a760-5477-4e86-83ca-a8cc78fb1bbd
-- title:
--   PAdic Hodge: trunc Eval subst
-- statement:
--   The PAdic Hodge construction uses the trunc Eval subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LogMul.lean#L59-L65

import Mathlib
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open PowerSeries
variable {S : Type*} [CommRing S] [Algebra ℚ S]

theorem GroundTheory.PAdicHodge.truncEval_subst {n : ℕ} {s : S} (hs : s ^ n = 0) {g : ℚ⟦X⟧} (hg : constantCoeff g = 0)
    (f : ℚ⟦X⟧) :
    truncEval s hs (f.subst g) = truncEval (truncEval s hs g) (truncEval_pow_eq_zero hs hg) f := by sorry
