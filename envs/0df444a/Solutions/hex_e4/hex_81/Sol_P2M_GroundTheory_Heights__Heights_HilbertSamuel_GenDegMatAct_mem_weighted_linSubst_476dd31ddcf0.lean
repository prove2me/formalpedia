-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_mem_weighted_linSubst_476dd31ddcf0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:36.564072+00:00
-- url     : https://prove2.me/submissions/09112c64-ce97-457b-8781-80262d995d26

import Mathlib
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_2c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegMatAct
import Theorems.hex_27.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isHomogeneous_linSubst_730ff91634b4
import Theorems.hex_bb.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegMatAct_isWeightedHomogeneous_iff_4ae8da8b4a48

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
variable {κ : Type} [Fintype κ]
open GroundTheory.Heights₂.Heights.NumbersDVR
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
theorem _root_.solution (B : Matrix (Ix κ) (Ix κ) ℚ) {m : Unit → ℕ} {f : MvPolynomial (Ix κ) ℚ}
    (hf : f ∈ weightedHomogeneousSubmodule ℚ (blockWeight (GlobalTheory κ)) m) :
    linSubst B f ∈ weightedHomogeneousSubmodule ℚ (blockWeight (GlobalTheory κ)) m := by
  rw [mem_weightedHomogeneousSubmodule, isWeightedHomogeneous_iff] at hf ⊢
  exact isHomogeneous_linSubst B hf
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegMatAct
