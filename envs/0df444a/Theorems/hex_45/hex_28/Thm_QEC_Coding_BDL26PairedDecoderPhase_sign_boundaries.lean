-- Prove2me | Theorems.hex_45.hex_28.Thm_QEC_Coding_BDL26PairedDecoderPhase_sign_boundaries
-- name    : QEC.Coding.BDL26PairedDecoderPhase.sign_boundaries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T18:29:05.582765+00:00
-- url     : https://prove2.me/theorems/4528cdf3-2753-45bf-aa51-1ffa1d9e1469
-- title:
--   BDL26 Paired Decoder Phase: sign boundaries
-- statement:
--   The BDL26 Paired Decoder Phase construction uses the sign boundaries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L441-L449
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L441-L449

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

theorem QEC.Coding.BDL26PairedDecoderPhase.sign_boundaries (phase : ZMod 2) (s : Visible S n)
    (E : Binary (Physical S (n + 2))) :
    ((∃ a, wordLinearMapTranspose (xSyndrome S (n + 2)) a =
        (residual S n s (binaryMul (binarySign phase) E)).vector.xPart) ↔
      ∃ a, wordLinearMapTranspose (xSyndrome S (n + 2)) a = (residual S n s E).vector.xPart) ∧
    ((∃ b, wordLinearMapTranspose (zSyndrome S (n + 2)) b =
        (residual S n s (binaryMul (binarySign phase) E)).vector.zPart) ↔
      ∃ b, wordLinearMapTranspose (zSyndrome S (n + 2)) b = (residual S n s E).vector.zPart) := by sorry
