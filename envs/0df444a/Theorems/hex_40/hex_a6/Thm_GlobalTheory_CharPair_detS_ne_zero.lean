-- Prove2me | Theorems.hex_40.hex_a6.Thm_GlobalTheory_CharPair_detS_ne_zero
-- name    : GlobalTheory.CharPair.detS_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:31.105329+00:00
-- url     : https://prove2.me/theorems/40a61c53-8487-588e-be61-eb18acec0210
-- title:
--   Char Pair: det S ne zero
-- statement:
--   The Char Pair construction uses the det S ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean#L76-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean#L76-L85

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.CharPair
variable (P Q R S : ℕ)
variable {P Q}
variable (P Q)

theorem GlobalTheory.CharPair.detS_ne_zero (P Q S : ℕ) (h : Q ≤ S) : detS P Q S h ≠ 0 := by sorry
