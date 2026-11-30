-- Prove2me | Theorems.hex_17.hex_a0.Thm_GlobalTheory_TwistDatumRight_lowZero_mul_right_iff
-- name    : GlobalTheory.TwistDatumRight.lowZero_mul_right_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:11:19.008141+00:00
-- url     : https://prove2.me/theorems/17a0fb05-2d0d-53fe-81e2-69d3d5b8399b
-- title:
--   Twist Datum Right: low Zero mul right iff
-- statement:
--   The Twist Datum Right construction uses the low Zero mul right iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowZeroMulRightIff.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowZeroMulRightIff.lean#L25-L29

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Datum
open scoped Matrix
open GlobalTheory GlobalTheory.TwistDatumRight
variable {κ : Type} [CommRing κ] {b r : ℕ}

theorem GlobalTheory.TwistDatumRight.lowZero_mul_right_iff (y : Matrix (Fin b) (Fin r) κ) (h : GL (Fin r) κ) :
    LowZero r (y * h.1) ↔ LowZero r y := by sorry
