-- Prove2me | Theorems.hex_39.hex_34.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_reducedRow_pairing_eq_zero_of_ne
-- name    : QEC.Distillation.Triorthogonal.BinaryRowFamily.reducedRow_pairing_eq_zero_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:37:17.002162+00:00
-- url     : https://prove2.me/theorems/3934ccca-32dc-4ab1-983c-3fd6a36d7942
-- title:
--   Binary Row Family: reduced Row pairing eq zero of ne
-- statement:
--   The Binary Row Family construction uses the reduced Row pairing eq zero of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Transversal.lean#L1434-L1449
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Transversal.lean#L1434-L1449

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

theorem QEC.Distillation.Triorthogonal.BinaryRowFamily.reducedRow_pairing_eq_zero_of_ne
    (R : BinaryRowFamily OddRow EvenRow Col) (hR : R.IsTriorthogonal)
    {r s : R.ReducedRowIndex} (hrs : r ≠ s) :
    wordPairing (R.reducedRow r) (R.reducedRow s) = 0 := by sorry
