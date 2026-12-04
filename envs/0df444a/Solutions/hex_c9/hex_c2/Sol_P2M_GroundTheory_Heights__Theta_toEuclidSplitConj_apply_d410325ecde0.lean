-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_toEuclidSplitConj_apply_d410325ecde0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:58:25.395508+00:00
-- url     : https://prove2.me/submissions/bca52d24-1918-4bbc-b21d-659eff8dc66c

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  Module
open scoped NumberField.AdeleRing SchwartzMap FourierTransform Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (x : (ι ⊕ κ) → mixedSpace K) :
    toEuclidSplitConj K ι κ x = (fun i ↦ x (.inl i), toEuclidPiConj K fun k ↦ x (.inr k)) := rfl
end GroundTheory.Heights₂.Theta
