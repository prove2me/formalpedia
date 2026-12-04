-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_finitePartialFourier_smul_489836fdb8df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:10.124485+00:00
-- url     : https://prove2.me/submissions/602a0aaf-a984-4482-86fd-a2a613272739

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
import Theorems.hex_12.hex_bc.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_smul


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
theorem _root_.solution (c : ℂ) (g : ((ι ⊕ κ) → 𝔸ᶠ[K]) → ℂ) :
    finitePartialFourier (c • g) = c • finitePartialFourier g := by
  funext x
  exact congrFun (finiteFourierPi_smul (K := K) c _) _
end GroundTheory.Heights₂.Theta
