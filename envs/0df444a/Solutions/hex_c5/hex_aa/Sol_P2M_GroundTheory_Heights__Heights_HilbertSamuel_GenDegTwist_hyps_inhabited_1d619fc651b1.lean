-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegTwist_hyps_inhabited_1d619fc651b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:29:24.600191+00:00
-- url     : https://prove2.me/submissions/e829a0a2-b42a-4ad8-b9ed-523cfee317bc

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Theorems.hex_37.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_coord_mem_chartLat_6852cb6ab808
import Theorems.hex_db.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_genDeg_fsLine1_9b5b036d3a3b
import Theorems.hex_59.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_generatesOn_coords_50c56330d638
import Theorems.hex_92.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isArithVar_y__5050707623b3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenDegTwist
theorem _root_.solution :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (1 + 1) ∧
      (∀ j : Fin 2, y ⟨(), j⟩ ∈ chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a 1) ∧
      KH.GeneratesOn (ι := GlobalTheory (Fin 2)) y fsLine1.a (fun j : Fin 2 => y ⟨(), j⟩) ∧
      0 < genDeg (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) 1 fsLine1.a :=
  ⟨isArithVar_y', coord_mem_chartLat, generatesOn_coords, by rw [genDeg_fsLine1]; norm_num⟩
end GenDegTwist
end GroundTheory.Heights₂.Heights.HilbertSamuel
