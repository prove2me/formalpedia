-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_finitePartialFourier_add_c7e7dcd60cf7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:07.343521+00:00
-- url     : https://prove2.me/submissions/024b95bd-8706-4711-8c0a-ed8a56857266

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Definitions.hex_54.hex_87.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierAdelicPi
import Theorems.hex_c9.hex_6d.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_add
import Theorems.hex_70.hex_40.Thm_GroundTheory_Automorphic_GJMatrix_integrable_of_mem_finiteSchwartzBruhatPi
import Theorems.hex_11.hex_c2.Thm_P2M_GroundTheory_Heights__Theta_finiteSchwartzBruhatPi_sumElim_mem_39975b124e20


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
theorem _root_.solution {g₁ g₂ : ((ι ⊕ κ) → 𝔸ᶠ[K]) → ℂ}
    (h₁ : g₁ ∈ finiteSchwartzBruhatPi K) (h₂ : g₂ ∈ finiteSchwartzBruhatPi K) :
    finitePartialFourier (g₁ + g₂) = finitePartialFourier g₁ + finitePartialFourier g₂ := by
  funext x
  have e := finiteFourierPi_add
    (integrable_of_mem_finiteSchwartzBruhatPi (finiteSchwartzBruhatPi_sumElim_mem h₁ fun i ↦ x (.inl i)))
    (integrable_of_mem_finiteSchwartzBruhatPi (finiteSchwartzBruhatPi_sumElim_mem h₂ fun i ↦ x (.inl i)))
  exact congrFun e _
end GroundTheory.Heights₂.Theta
