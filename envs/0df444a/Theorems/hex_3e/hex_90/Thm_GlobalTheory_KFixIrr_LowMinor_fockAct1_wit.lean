-- Prove2me | Theorems.hex_3e.hex_90.Thm_GlobalTheory_KFixIrr_LowMinor_fockAct1_wit
-- name    : GlobalTheory.KFixIrr.LowMinor.fockAct1_wit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:13:08.574367+00:00
-- url     : https://prove2.me/theorems/3e90f6cd-8f42-5932-b7d2-72107e1cd4ba
-- title:
--   Low Minor: fock Act1 wit
-- statement:
--   The Low Minor construction uses the fock Act1 wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentNonzero.lean#L133-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowestDegreeComponentNonzero.lean#L133-L154

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockSplit
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.LowMinor
variable {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.LowMinor.fockAct1_wit (h : P ≤ R) (h' : Q ≤ S) (k k' : ℕ) (x : ℚ) (hk : x - cPair R S = k)
    (hk' : x + cPair R S = k') (Z : Mat P Q) (hZ : IsKC Z) :
    fockAct1 P Q R S Z (wit P Q R S h h' k k') = ((x : ℂ) * Z.trace) • wit P Q R S h h' k k' := by sorry
