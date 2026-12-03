-- Prove2me | Theorems.hex_21.hex_61.Thm_GroundTheory_PAdicHodge_TeichLift_ptPi_ptElt
-- name    : GroundTheory.PAdicHodge.TeichLift.ptPi_ptElt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:01.939975+00:00
-- url     : https://prove2.me/theorems/21613550-2dc9-556a-8d90-7f5b5472c4d3
-- title:
--   Teich Lift: pt Pi pt Elt
-- statement:
--   The Teich Lift construction uses the pt Pi pt Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L22-L29

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_03.hex_14.Thm_GroundTheory_PAdicHodge_TeichLift_isPrimOne_ptElt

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.ptPi_ptElt {c : L} (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) :
    T.ptPi (T.isPrimOne_ptElt hc0 hc1) = T.ptSharp (T.isPrimOne_ptElt hc0 hc1) c := by sorry
