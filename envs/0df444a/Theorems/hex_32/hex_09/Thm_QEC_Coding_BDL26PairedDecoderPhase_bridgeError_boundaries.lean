-- Prove2me | Theorems.hex_32.hex_09.Thm_QEC_Coding_BDL26PairedDecoderPhase_bridgeError_boundaries
-- name    : QEC.Coding.BDL26PairedDecoderPhase.bridgeError_boundaries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T15:38:56.011421+00:00
-- url     : https://prove2.me/theorems/3209586e-3996-49d0-9e44-b4e6471574ca
-- title:
--   BDL26 Paired Decoder Phase: bridge Error boundaries
-- statement:
--   The BDL26 Paired Decoder Phase construction uses the bridge Error boundaries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L536-L542
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L536-L542

import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
import Definitions.hex_99.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_SectorTranslation
import Definitions.hex_47.hex_6e.Def_QEC_Coding_Stabilizer_GoodSyndromeProtectedSector
import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderPhase
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_27
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_28

theorem QEC.Coding.BDL26PairedDecoderPhase.bridgeError_boundaries (s t : Visible S n) :
    (∃ a, wordLinearMapTranspose (xSyndrome S (n + 2)) a =
      (residual S n s (bridgeError S n s t)).vector.xPart) ∧
    (∃ b, wordLinearMapTranspose (zSyndrome S (n + 2)) b =
      (residual S n s (bridgeError S n s t)).vector.zPart) := by sorry
