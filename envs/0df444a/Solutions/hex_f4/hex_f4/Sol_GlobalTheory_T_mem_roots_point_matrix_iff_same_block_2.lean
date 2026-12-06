-- Prove2me | solution 2 for GlobalTheory.T.mem_roots_point_matrix_iff_same_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:12:36.113686+00:00
-- url     : https://prove2.me/submissions/c76fbbeb-b565-495c-85d9-a5fd4b2212a2

import Mathlib
import Definitions.hex_e8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRootsPointMatrixIffSameBlock
import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordCont
import Definitions.hex_e2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRootsPointMatrixIffSameBlockStatement
import Theorems.hex_90.hex_10.Thm_GlobalTheory_roots_ptMat_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (n : ℕ) (w : Point K n) (a b : Fin n), (a, b) ∈ GlobalTheory.LoopV.roots (ptMat w) ↔ a < b ∧ Formalism.L2.SG.RealObj.blkOf w.1 a.1 = Formalism.L2.SG.RealObj.blkOf w.1 b.1 := by
  first | exact @GlobalTheory.roots_ptMat_iff | exact GlobalTheory.roots_ptMat_iff | (intros; apply GlobalTheory.roots_ptMat_iff <;> assumption)
end _root_.GlobalTheory.T
