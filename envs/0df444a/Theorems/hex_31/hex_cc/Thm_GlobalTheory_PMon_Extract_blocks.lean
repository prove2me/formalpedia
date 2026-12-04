-- Prove2me | Theorems.hex_31.hex_cc.Thm_GlobalTheory_PMon_Extract_blocks
-- name    : GlobalTheory.PMon.Extract.blocks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:20:21.941536+00:00
-- url     : https://prove2.me/theorems/31cc109e-5549-5db2-863e-c603d46d4a04
-- title:
--   Extract: blocks
-- statement:
--   The Extract construction uses the blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis.lean#L32-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis.lean#L32-L108

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_ea.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Extract

theorem GlobalTheory.PMon.Extract.blocks {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {r : ℕ} (S : Subring R)
    (E U : Fin r → GL n R) (d : n × Fin r → R) (hd : ∀ x, IsUnit (d x))
    (W W' : Matrix (n × Fin r) (n × Fin r) R) (hW : ∀ i j, W i j ∈ S) (hW' : ∀ i j, W' i j ∈ S)
    (hWW : W * W' = 1)
    (h : Matrix.blockDiagonal (fun m => (E m : Matrix n n R)) =
      Matrix.blockDiagonal (fun m => (U m : Matrix n n R)) * Matrix.diagonal d * W) (m : Fin r) :
    ∃ V : GL n R, (∀ i j, (V : Matrix n n R) i j ∈ S) ∧ (∀ i j, ((V⁻¹ : GL n R) : Matrix n n R) i j ∈ S) ∧
      (E m : Matrix n n R) = (U m : Matrix n n R) * Matrix.diagonal (fun j => d (j, m)) * (V : Matrix n n R) := by sorry
