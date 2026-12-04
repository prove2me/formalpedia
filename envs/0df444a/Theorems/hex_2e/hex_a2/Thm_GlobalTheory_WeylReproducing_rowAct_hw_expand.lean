-- Prove2me | Theorems.hex_2e.hex_a2.Thm_GlobalTheory_WeylReproducing_rowAct_hw_expand
-- name    : GlobalTheory.WeylReproducing.rowAct_hw_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:54:41.413316+00:00
-- url     : https://prove2.me/theorems/2ea2a8c0-4547-5f26-ae18-e546b67782f1
-- title:
--   Weyl Reproducing: row Act hw expand
-- statement:
--   The Weyl Reproducing construction uses the row Act hw expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnMinorProductsFockReproducingIdentity.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnMinorProductsFockReproducingIdentity.lean#L37-L51

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_d5.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnMinorProductsFockReproducingIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylReproducing
open Formalism.GradedWeylDivisibility GlobalTheory.WeylMinorDual

theorem GlobalTheory.WeylReproducing.rowAct_hw_expand (N : ℕ) (Y : YoungDiagram) (hY : Y.colLen 0 ≤ N) (x : Fin N × Fin N → ℚ) :
    rowAct ℚ (Matrix.of fun a s : Fin N => x (a, s)).transpose (hw ℚ le_rfl (fun r : Fin N => Y.rowLen r)) =
      ∑ J : GlobalTheory.WeylLatDualProof.IncreasingRowChoicePerColumn N Y, C (eval x (colProd ℚ N Y hY J)) * colProd ℚ N Y hY J := by sorry
