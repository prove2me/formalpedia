-- Prove2me | Theorems.hex_0f.hex_9e.Thm_GlobalTheory_CNorm_kNorm_eq_top_of_pow
-- name    : GlobalTheory.CNorm.kNorm_eq_top_of_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:38:20.511042+00:00
-- url     : https://prove2.me/theorems/0f9ea8b2-f679-52d7-965f-8fdbb33229f5
-- title:
--   CNorm: k Norm eq top of pow
-- statement:
--   The CNorm construction uses the k Norm eq top of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/UnitsLocalKummerNormsEqTopOfPow.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/UnitsLocalKummerNormsEqTopOfPow.lean#L9-L25

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_07.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitNormEqOfAlgHom
import Definitions.hex_fb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitsLocalKummerNormsEqTopOfPow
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
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.kNorm_eq_top_of_pow : ∀ (p : ℕ) (F L : Type) [Field F] [Field L] [CharZero L] (φ : F →+* L) (δ : F) (r : L), 0 < p → δ ≠ 0 → r ^ p = φ δ → kNorm p φ δ = ⊤ := by sorry
