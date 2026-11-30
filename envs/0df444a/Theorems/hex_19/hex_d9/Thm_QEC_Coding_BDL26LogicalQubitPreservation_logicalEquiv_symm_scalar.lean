-- Prove2me | Theorems.hex_19.hex_d9.Thm_QEC_Coding_BDL26LogicalQubitPreservation_logicalEquiv_symm_scalar
-- name    : QEC.Coding.BDL26LogicalQubitPreservation.logicalEquiv_symm_scalar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:33:40.325511+00:00
-- url     : https://prove2.me/theorems/19d99da1-2959-4bd3-b198-79f2dde078a6
-- title:
--   BDL26 Logical Qubit Preservation: logical Equiv symm scalar
-- statement:
--   The inverse scalar is the complete selected-prefix seed representative.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LogicalQubitPreservation.lean#L130-L138
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LogicalQubitPreservation.lean#L130-L138

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalQubitPreservation
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge MultiscaleDecoder
open scoped Classical

theorem QEC.Coding.BDL26LogicalQubitPreservation.logicalEquiv_symm_scalar (S : OddScale) (n : Nat) (c : Field) :
    (logicalEquiv S n).symm c = logicalClass S n
      (prefixRepresentative S n (c • BDL26SeedCohomology.seedElement)) := by sorry
