-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_isSheet_pt__0299b83197ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:06:20.629173+00:00
-- url     : https://prove2.me/submissions/26f4e5be-3053-462a-868d-25cf3bf5f40a

import Mathlib
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_db.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopBasisChange
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_73.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordArInt
import Theorems.hex_77.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_pt_pt_244da824244f
import Theorems.hex_47.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_segreMap_segreMap_a30d974969c6
import Theorems.hex_56.hex_35.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_segre_pt_05248e61a9e1
import Theorems.hex_38.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_differentiableAt_pt_8c8fe267b5ee
import Theorems.hex_e5.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordArithIntersection_mem_mcPts_7da2f4be74da
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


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
theorem _root_.solution (hAB : A * B = 1) (hBA : B * A = 1) {Q : Ideal (MRing (dualBlocks X))}
    {Ψ₂ : (((k : Unit) → dualBlocks Y k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} {y : Fin e → ℂ}
    {w₂ : ((k : Unit) → dualBlocks Y k) → ℂ} {γ : (Fin e → ℂ) → (Σ _ : Unit, X) → ℂ}
    (h : IsSheet Q (Ψ₂ ∘ₗ segreMap A) y (segreMap B w₂) γ) :
    IsSheet (Q.comap (intCoordSubst A)) Ψ₂ y w₂ (fun y' => intCoordPt A (γ y')) := by
  refine ⟨by rw [segre_pt, h.1, segreMap_segreMap hBA], h.2.mono fun y' hy' => ⟨differentiableAt_pt A hy'.1,
    ?_, ?_⟩⟩
  · rw [mem_mcPts hAB hBA, pt_pt hAB]
    exact hy'.2.1
  · rw [segre_pt]
    exact hy'.2.2
end GroundTheory.Heights₂.Heights.IntegralCoordArithIntersection
