-- Prove2me | Theorems.hex_0e.hex_37.Thm_GlobalTheory_CharPair_detR_ne_zero
-- name    : GlobalTheory.CharPair.detR_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:08:37.697629+00:00
-- url     : https://prove2.me/theorems/0e375cba-9df9-5fcf-a5b5-354b40f90151
-- title:
--   Char Pair: det R ne zero
-- statement:
--   The Char Pair construction uses the det R ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean#L65-L74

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

theorem GlobalTheory.CharPair.detR_ne_zero (P Q R : ℕ) (h : P ≤ R) : detR P Q R h ≠ 0 := by sorry
