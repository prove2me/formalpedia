-- Prove2me | Theorems.hex_3f.hex_84.Thm_GlobalTheory_JacLineGL_unip_shape
-- name    : GlobalTheory.JacLineGL.unip_shape
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:34:53.451252+00:00
-- url     : https://prove2.me/theorems/3f84f5d4-65f8-5982-b034-1c4c0c7e5278
-- title:
--   Jac Line GL: unip shape
-- statement:
--   The Jac Line GL construction uses the unip shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMapIntertwinerUnique.lean#L80-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMapIntertwinerUnique.lean#L80-L96

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharInducedJacquetStatement
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUnique
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KSplit GlobalTheory.RankFibre GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.JacLineGL.unip_shape {a b : ℕ} {u : GL (Fin (a + (b + 2))) k} (hu : u ∈ unipRad k (part3 a b)) :
    u.val.submatrix (JacLine.blk3 a b) (JacLine.blk3 a b) =
      fromBlocks 1 (of fun i j => u.val (JacLine.blk3 a b (Sum.inl i)) (JacLine.blk3 a b (Sum.inr j))) 0
        (fromBlocks 1 (of fun i j => u.val (JacLine.blk3 a b (Sum.inr (Sum.inl i)))
          (JacLine.blk3 a b (Sum.inr (Sum.inr j)))) 0 1) := by sorry
