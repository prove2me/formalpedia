-- Prove2me | Theorems.hex_01.hex_51.Thm_QEC_Coding_QuantumTanner_LeftRightCayleySquareComplex_rowWeight_le_unionDegree_active
-- name    : QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.rowWeight_le_unionDegree_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T00:52:04.004212+00:00
-- url     : https://prove2.me/theorems/01510e66-0b30-4637-9c20-64296ec2b249
-- title:
--   Left Right Cayley Square Complex: row Weight le union Degree active
-- statement:
--   Nonzero entries in one row supply that many right-edge labels into the
--   actual opposite-side support. No simple-graph assumption is required.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/HeavyEdges.lean#L145-L158
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/HeavyEdges.lean#L145-L158

import Definitions.hex_1f.hex_a2.Def_QEC_Coding_QuantumTanner_CayleyLink
import Definitions.hex_1f.hex_93.Def_QEC_Coding_QuantumTanner_NormalViews
import Definitions.hex_03.hex_09.Def_QEC_Coding_QuantumTanner_ViewAssembly
import Definitions.hex_bd.hex_d6.Def_QEC_Coding_ExpanderCodes_MixingDegree
import Definitions.hex_06.hex_07.Def_QEC_Coding_QuantumTanner_HeavyEdges
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex
open Classical QEC.Coding.SmallSetExpansion
universe v
variable {G A B Square : Type v} [Group G] [Fintype G] [Fintype A] [Fintype B]
  [Fintype Square]

theorem QEC.Coding.QuantumTanner.LeftRightCayleySquareComplex.rowWeight_le_unionDegree_active
    (X : LeftRightCayleySquareComplex G A B Square) (hX : X.HasCayleyLinkIdentities)
    (x : Word (ZMod 2) Square) (g : G) (side : Bool) (a : A) :
    HammingWeight (rowRestriction a (X.localRestriction (g, side) x)) ≤
      ∑ h ∈ X.activeVerticesOnSide (!side) x, X.unionCayleyGraph g h := by sorry
