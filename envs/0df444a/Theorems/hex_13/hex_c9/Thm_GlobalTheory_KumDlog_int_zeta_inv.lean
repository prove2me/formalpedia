-- Prove2me | Theorems.hex_13.hex_c9.Thm_GlobalTheory_KumDlog_int_zeta_inv
-- name    : GlobalTheory.KumDlog.int_zeta_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:03:34.810713+00:00
-- url     : https://prove2.me/theorems/13c96950-ad5d-5317-8acf-a3e749d67995
-- title:
--   Kum Dlog: int zeta inv
-- statement:
--   The Kum Dlog construction uses the int zeta inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerTowerQqPowLevelEqQ.lean#L93-L94

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KumDlog
open GlobalTheory.K5
variable {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.KumDlog.int_zeta_inv (T : Tower p Ω) (n : ℕ) : IsInt p (T.ζ n)⁻¹ := by sorry
