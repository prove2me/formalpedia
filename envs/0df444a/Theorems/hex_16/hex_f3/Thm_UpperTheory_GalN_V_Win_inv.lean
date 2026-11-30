-- Prove2me | Theorems.hex_16.hex_f3.Thm_UpperTheory_GalN_V_Win_inv
-- name    : UpperTheory.GalN.V.Win.inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:52.306793+00:00
-- url     : https://prove2.me/theorems/16f3db47-6ccf-4aed-8f5f-dffb5cebca04
-- title:
--   Win: inv
-- statement:
--   The Win construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L104-L110

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V

theorem UpperTheory.GalN.V.Win.inv {q : ℕ} (hq : 0 < q) {wt : ℝ} {B : Multiset ℂ} (h : Win q (-wt) B) : Win q wt (B.map (·⁻¹)) := by sorry
