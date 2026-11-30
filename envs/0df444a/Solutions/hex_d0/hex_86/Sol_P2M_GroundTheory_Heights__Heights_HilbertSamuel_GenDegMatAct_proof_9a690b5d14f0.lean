-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_proof_9a690b5d14f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:43:24.571851+00:00
-- url     : https://prove2.me/submissions/47e26521-ebb1-43dc-a27c-819f2c075a69

import Mathlib
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_2c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegMatAct
import Theorems.hex_ed.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_exists_inv_de7f1533a01a
import Theorems.hex_3a.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_coordIdeal_matAct_3710921bf894
import Theorems.hex_c9.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_map_coordIdeal_int_a60b8fca8f13
import Theorems.hex_6e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_hilbFn_comap_83d67ae6c3fe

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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenDegMatAct
theorem _root_.solution : GenDegMatAct.Statement := by
  intro D Ω _ _ κ _ x B hB
  classical
  obtain ⟨B', h₁, h₂⟩ := GenDegMatAct.exists_inv hB
  unfold genDeg
  rw [GenDegMatAct.map_coordIdeal_int, GenDegMatAct.map_coordIdeal_int, GenDegMatAct.coordIdeal_matAct]
  unfold NumbersDVR.intNum
  congr 2
  convert GenDegMatAct.hilbFn_comap B B' h₁ h₂ (coordIdeal ℚ x)
end GenDegMatAct
end GroundTheory.Heights₂.Heights.HilbertSamuel
