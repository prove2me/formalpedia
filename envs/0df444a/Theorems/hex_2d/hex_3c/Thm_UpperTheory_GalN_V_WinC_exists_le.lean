-- Prove2me | Theorems.hex_2d.hex_3c.Thm_UpperTheory_GalN_V_WinC_exists_le
-- name    : UpperTheory.GalN.V.WinC.exists_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:27.308232+00:00
-- url     : https://prove2.me/theorems/2d3cb9e2-f9a3-473d-b9ab-5d514cb80964
-- title:
--   Win C: exists le
-- statement:
--   The Win C construction uses the exists le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L60-L82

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

theorem UpperTheory.GalN.V.WinC.exists_le {c s : ℝ} {B : Multiset ℂ} (h : WinC c s B) (hc : 0 < c) (hB : B ≠ 0) : ∃ b ∈ B, ‖b‖ ≤ c := by sorry
