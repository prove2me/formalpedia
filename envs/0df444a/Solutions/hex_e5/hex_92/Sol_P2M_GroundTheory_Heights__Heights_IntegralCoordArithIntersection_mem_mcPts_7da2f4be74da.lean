-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:59:07.759078+00:00
-- url     : https://prove2.me/submissions/6b7e3009-17e6-4f58-91b4-2264e4844a7e

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
import Theorems.hex_77.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_pt_pt_244da824244f
import Theorems.hex_e6.hex_91.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_eval_subst_fb2bbbbf18b8
import Theorems.hex_5f.hex_70.Thm_P2M_GroundTheory_Heights__Heights_TopDualBasisChange_subst_subst_bf0f9f6b7671


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
set_option linter.unusedSectionVars false
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {e : ℕ}
variable {A : Matrix X Y ℤ} {B : Matrix Y X ℤ}
namespace GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
theorem _root_.solution (hAB : A * B = 1) (hBA : B * A = 1) (Q : Ideal (MRing (dualBlocks X)))
    (z₂ : (Σ _ : Unit, Y) → ℂ) :
    z₂ ∈ mcPts (Q.comap (intCoordSubst A)) ↔ intCoordPt B z₂ ∈ mcPts Q := by
  constructor
  · rintro ⟨hz, hf⟩
    refine ⟨intCoordPt_ne_zero ⟨A, hBA⟩ hz, fun g hg => ?_⟩
    rw [← eval_subst]
    apply hf
    rw [Ideal.mem_comap, TopDualBasisChange.subst_subst hAB]
    exact hg
  · rintro ⟨hz, hf⟩
    refine ⟨?_, fun f hf' => ?_⟩
    · have := intCoordPt_ne_zero ⟨B, hAB⟩ hz
      rwa [pt_pt hBA] at this
    · rw [← TopDualBasisChange.subst_subst hBA f, eval_subst]
      exact hf _ (Ideal.mem_comap.1 hf')
end GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
