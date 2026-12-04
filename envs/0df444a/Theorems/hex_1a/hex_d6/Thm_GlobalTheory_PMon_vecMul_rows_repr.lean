-- Prove2me | Theorems.hex_1a.hex_d6.Thm_GlobalTheory_PMon_vecMul_rows_repr
-- name    : GlobalTheory.PMon.vecMul_rows_repr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:24:21.089488+00:00
-- url     : https://prove2.me/theorems/1ad63505-059f-5061-8315-36e86dbf51d8
-- title:
--   PMon: vec Mul rows repr
-- statement:
--   The PMon construction uses the vec Mul rows repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReducibleOfStableRationalRowSubspace.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReducibleOfStableRationalRowSubspace.lean#L20-L25

import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_7f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReducibleOfStableRationalRowSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.vecMul_rows_repr {E : Type} [Field E] {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n E (n → E)) (v : n → E) :
    Matrix.vecMul (b.repr v) (Matrix.of fun i j => b i j) = v := by sorry
