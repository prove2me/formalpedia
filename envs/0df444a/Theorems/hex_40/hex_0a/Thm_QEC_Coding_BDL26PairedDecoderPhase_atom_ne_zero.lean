-- Prove2me | Theorems.hex_40.hex_0a.Thm_QEC_Coding_BDL26PairedDecoderPhase_atom_ne_zero
-- name    : QEC.Coding.BDL26PairedDecoderPhase.atom_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T18:04:48.029537+00:00
-- url     : https://prove2.me/theorems/400a2be9-d3e0-4435-94c3-75d6036d2fc1
-- title:
--   BDL26 Paired Decoder Phase: atom ne zero
-- statement:
--   The BDL26 Paired Decoder Phase construction uses the atom ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L139-L140
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L139-L140

import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
import Definitions.hex_99.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_SectorTranslation
import Definitions.hex_47.hex_6e.Def_QEC_Coding_Stabilizer_GoodSyndromeProtectedSector
import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
import Theorems.hex_18.hex_81.Thm_QEC_Coding_BDL26SectorTranslation_atom_ne_zero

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

theorem QEC.Coding.BDL26PairedDecoderPhase.atom_ne_zero (s : Visible S n) : atom S n s ≠ 0 := by sorry
