-- Prove2me | Theorems.hex_0a.hex_bb.Thm_GlobalTheory_PD_rA_le_of_subset
-- name    : GlobalTheory.PD.rA_le_of_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:37.189334+00:00
-- url     : https://prove2.me/theorems/0abb93ca-24ac-534b-870a-4611cac23cf6
-- title:
--   PD: r A le of subset
-- statement:
--   The PD construction uses the r A le of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulMemOmAOfMemRA.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulMemOmAOfMemRA.lean#L14-L17

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_45.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemOmAOfMemRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.PD
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} {x : Fin (d + 1) → F}

theorem GlobalTheory.PD.rA_le_of_subset {I J : Finset (Fin (d + 1))} (h : I ⊆ J) : rA k x I ≤ rA k x J := by sorry
