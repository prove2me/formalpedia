-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_ColSpanFactor_proof_fec0c1120457
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:17.803446+00:00
-- url     : https://prove2.me/submissions/42ff1c61-a20c-413c-b4bb-6e27f83e2e89

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_3e.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PColSpanFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
namespace ColSpanFactor
theorem _root_.solution : ColSpanFactor.Statement := by
  intro N r h A g _hA hg hspan
  have hmem : ∀ b : Fin r, (fun p => firstCols g r h p b) ∈
      Submodule.span ℂ (Set.range fun a : Fin r => fun p => firstCols A r h p a) :=
    fun b => hspan (Submodule.subset_span ⟨b, rfl⟩)
  choose c hc using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hmem b)
  let M : Matrix (Fin r) (Fin r) ℂ := fun a b => c b a
  have hM : firstCols g r h = firstCols A r h * M := by
    ext p b
    rw [← congrFun (hc b) p]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨M, hM, fun hdet => ?_⟩
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hli : LinearIndependent ℂ (fun a : Fin r => fun p => firstCols g r h p a) :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hg).comp _ (Fin.castLE_injective h)
  have hgx : firstCols g r h *ᵥ x = 0 := by
    rw [hM, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hsum : ∑ a, x a • (fun p => firstCols g r h p a) = 0 := by
    ext p
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hgx p
  exact hx0 (funext fun a => Fintype.linearIndependent_iff.1 hli x hsum a)
end ColSpanFactor
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
