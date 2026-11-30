-- Prove2me | Theorems.hex_1a.hex_10.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_reducedRow_weight_eq
-- name    : QEC.Distillation.Triorthogonal.BinaryRowFamily.reducedRow_weight_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:37:21.528222+00:00
-- url     : https://prove2.me/theorems/1a106892-9d9d-4f37-8079-1f1354eacb05
-- title:
--   Binary Row Family: reduced Row weight eq
-- statement:
--   The Binary Row Family construction uses the reduced Row weight eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Transversal.lean#L1412-L1432
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Transversal.lean#L1412-L1432

import Definitions.hex_55.hex_67.Def_QEC_Distillation_Triorthogonal_CSS
import Definitions.hex_2a.hex_e3.Def_QEC_Distillation_Triorthogonal_Transversal
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open Semantics
open Coding
open Coding.PauliSymplectic
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
variable {Index : Type u} [Fintype Index] [DecidableEq Index]
universe uO uE uC
open QEC.Distillation.Triorthogonal.BinaryRowFamily
variable {OddRow : Type uO} {EvenRow : Type uE} {Col : Type uC}
variable [Fintype OddRow] [Fintype EvenRow] [Fintype Col]
variable [DecidableEq OddRow] [DecidableEq EvenRow] [DecidableEq Col]

theorem QEC.Distillation.Triorthogonal.BinaryRowFamily.reducedRow_weight_eq
    (R : BinaryRowFamily OddRow EvenRow Col) (hR : R.IsTriorthogonal)
    (r : R.ReducedRowIndex) :
    HammingWeight (R.reducedRow r) =
      R.reducedRowParity r + 2 * R.rowGamma r := by sorry
