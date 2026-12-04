-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ClosedSubgroupUnits.exp_dLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:27:58.464485+00:00
-- url     : https://prove2.me/submissions/41923f83-6316-47f4-8d26-58ff69f28b2a

import Mathlib
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_97.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothLogMemLieAlg
import Definitions.hex_8f.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsClosedMatrixGroupImage
import Theorems.hex_af.hex_b3.Thm_GlobalTheory_CompanionTheory_ClosedSubgroupUnits_exp_blk
import Theorems.hex_05.hex_3e.Thm_GlobalTheory_CompanionTheory_ClosedSubgroupUnits_jHom_apply
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_CompanionTheory_ClosedSubgroupUnits_dLin_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open scoped Manifold ContDiff Topology
open MeasureTheory Set GroundTheory.Automorphic
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClosedSubgroupUnits
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {m : ℕ}
namespace GlobalTheory.CompanionTheory.ClosedSubgroupUnits
theorem _root_.solution (e : n ⊕ n ≃ Fin m) (X : Matrix n n ℂ) :
    NormedSpace.exp (dLin e X) = jHom e (expUnit ℝ (Matrix n n ℂ) X) := by
  rw [dLin_apply, exp_blk, jHom_apply, coe_expUnit, coe_expUnit_inv, ← Matrix.transpose_neg,
    Matrix.exp_transpose]
end GlobalTheory.CompanionTheory.ClosedSubgroupUnits
