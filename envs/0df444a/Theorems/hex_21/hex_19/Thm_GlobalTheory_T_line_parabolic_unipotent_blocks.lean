-- Prove2me | Theorems.hex_21.hex_19.Thm_GlobalTheory_T_line_parabolic_unipotent_blocks
-- name    : GlobalTheory.T.line_parabolic_unipotent_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:32:41.982965+00:00
-- url     : https://prove2.me/theorems/21196dcf-e1d1-5227-8265-7807534f508a
-- title:
--   T: line parabolic unipotent blocks
-- statement:
--   The T construction uses the line parabolic unipotent blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineParabolicUnipotentBlocksStatement.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineParabolicUnipotentBlocksStatement.lean#L14-L19

import Mathlib
import Definitions.hex_e9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineParabolicUnipotentBlocks
import Mathlib
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
import Definitions.hex_d9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineParabolicUnipotentBlocksStatement
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory.LineFrame
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.line_parabolic_unipotent_blocks : ∀ (k : Type) [Field k] (N m : ℕ) (hr : N = m + 2) (h2 : 2 ≤ N) (n : GL (Fin N) k),
    n ∈ unipRad k (linePlace h2) →
      ∃ (X : Matrix (Fin 1) (Fin m ⊕ Fin 1) k) (Y : Matrix (Fin m) (Fin 1) k),
        (n : Matrix (Fin N) (Fin N) k).submatrix (GlobalTheory.LineFrame.frameEquiv hr) (GlobalTheory.LineFrame.frameEquiv hr) =
          Matrix.fromBlocks 1 X 0 (Matrix.fromBlocks 1 Y 0 1) := by sorry
