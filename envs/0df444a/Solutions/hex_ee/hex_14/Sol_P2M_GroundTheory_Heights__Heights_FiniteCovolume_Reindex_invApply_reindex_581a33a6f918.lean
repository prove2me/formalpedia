-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_invApply_reindex_581a33a6f918
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:53:08.989811+00:00
-- url     : https://prove2.me/submissions/d3f56d19-f0bd-48e1-9fd6-443df768f729

import Mathlib
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
open NumberField GroundTheory.Automorphic Module Matrix Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W]
variable [NumberField E]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
theorem _root_.solution {h : HermitianForm F E W} {v : Basis ι E W} (e : ι ≃ κ)
    (g : archUnitary h v) (y : InfinitePlace E → ι → ℂ) :
    invApply (archReindex h v e g) (fun w => y w ∘ e.symm) = fun w => invApply g y w ∘ e.symm := by
  funext w
  rw [invApply, invApply, ← map_inv]
  change (reindex e e _) *ᵥ (y w ∘ e.symm) = _
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_symm,
    Equiv.symm_comp_self, Function.comp_id]
end GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
