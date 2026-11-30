-- Prove2me | Theorems.hex_39.hex_75.Thm_QEC_Coding_PauliSymplectic_finrank_binaryCSSLogicalBasisQuotient_eq
-- name    : QEC.Coding.PauliSymplectic.finrank_binaryCSSLogicalBasisQuotient_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:23:07.865191+00:00
-- url     : https://prove2.me/theorems/39757a3c-e952-4426-bc41-5ed338b85111
-- title:
--   Pauli Symplectic: finrank binary CSSLogical Basis Quotient eq
-- statement:
--   The algebraic binary CSS logical-basis quotient has dimension
--   `n - dim xCode - dim zCode`.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L2005-L2017
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L2005-L2017

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]
omit [DecidableEq ι]

theorem QEC.Coding.PauliSymplectic.finrank_binaryCSSLogicalBasisQuotient_eq
    (xCode zCode : LinearCode (ZMod 2) ι)
    (hdual : zCode.carrier ≤ xCode.dual.carrier) :
    Module.finrank (ZMod 2) (binaryCSSLogicalBasisQuotient xCode zCode) =
      Length (ZMod 2) ι - Dimension xCode - Dimension zCode := by sorry
