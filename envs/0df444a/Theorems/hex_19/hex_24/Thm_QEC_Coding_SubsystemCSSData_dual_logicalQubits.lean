-- Prove2me | Theorems.hex_19.hex_24.Thm_QEC_Coding_SubsystemCSSData_dual_logicalQubits
-- name    : QEC.Coding.SubsystemCSSData.dual_logicalQubits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:41:45.073981+00:00
-- url     : https://prove2.me/theorems/1924b957-a98e-4dbd-8c6e-8ed914bad787
-- title:
--   Subsystem CSSData: dual logical Qubits
-- statement:
--   The Subsystem CSSData construction uses the dual logical Qubits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/SubsystemDual.lean#L164-L167
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/SubsystemDual.lean#L164-L167

import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_af.hex_ca.Def_QEC_Coding_CSS_Subsystem
import Definitions.hex_dc.hex_24.Def_QEC_Coding_CSS_SubsystemDual
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.SubsystemCSSData
universe u v
variable {i0 i1 i2 : Type u} {LogicalZ LogicalX : Type v}
variable [Fintype i0] [Fintype i1] [Fintype i2]
variable [AddCommGroup LogicalZ] [Module (ZMod 2) LogicalZ]
variable [AddCommGroup LogicalX] [Module (ZMod 2) LogicalX]
variable [Module.Finite (ZMod 2) LogicalZ]
variable [Module.Finite (ZMod 2) LogicalX]

theorem QEC.Coding.SubsystemCSSData.dual_logicalQubits
    (D : SubsystemCSSData i0 i1 i2 LogicalZ LogicalX) :
    D.dual.logicalQubits = D.logicalQubits := by sorry
