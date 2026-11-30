-- Prove2me | Theorems.hex_45.hex_46.Thm_GlobalTheory_T_unitsLocalKummerNorms_eq_top_of_pow
-- name    : GlobalTheory.T.unitsLocalKummerNorms_eq_top_of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:04:04.551509+00:00
-- url     : https://prove2.me/theorems/45464d10-b596-54fb-bc0a-b6614e6baa4a
-- title:
--   T: units Local Kummer Norms eq top of pow
-- statement:
--   The T construction uses the units Local Kummer Norms eq top of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/UnitsLocalKummerNormsEqTopOfPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/UnitsLocalKummerNormsEqTopOfPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalKummerNormsEqTopOfPow
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalKummerNormsEqTopOfPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitsLocalKummerNorms_eq_top_of_pow : ∀ (p : ℕ) (F L : Type) [Field F] [Field L] [CharZero L] (φ : F →+* L) (δ : F) (r : L), 0 < p → δ ≠ 0 → r ^ p = φ δ → kNorm p φ δ = ⊤ := by sorry
