-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_isSheetAt_consOne_39631f9fd924
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:12:59.473422+00:00
-- url     : https://prove2.me/submissions/b3a96788-f6c7-4b99-bcfa-33614b1bd966

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_f5.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_tailProj_mulVec_88c4b9642889
import Theorems.hex_85.hex_04.Thm_P2M_GroundTheory_Heights__Heights_mem_zeroSet_affChartIdeal_3511a2d30686
import Theorems.hex_00.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_differentiable_consOne_f226fbbea0b8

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
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {e : ℕ} (y : Fin e → ℂ) :
    IsSheetAt (affChartIdeal e) (tailProj e) (Fin.cons 1 y) fun y' => (Fin.cons 1 y' : Fin (e + 1) → ℂ) := by
  refine ⟨Set.univ, isOpen_univ, trivial, (differentiable_consOne e).differentiableOn, ?_,
    fun y' _ => ⟨?_, ?_⟩, Set.univ, univ_mem, fun x' hx' _ => ?_⟩
  · rw [tailProj_mulVec, Fin.tail_cons]
  · rw [tailProj_mulVec, Fin.tail_cons]
  · rw [mem_zeroSet_affChartIdeal]
    rfl
  · rw [tailProj_mulVec]
    conv_lhs => rw [← Fin.cons_self_tail x']
    rw [(mem_zeroSet_affChartIdeal x').1 hx'.1]
end GroundTheory.Heights₂.Heights
