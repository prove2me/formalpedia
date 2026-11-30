-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_integrable_mul_char_of_mem_schwartzBruhatPi_03da3b99e4c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:59.210794+00:00
-- url     : https://prove2.me/submissions/7e623eac-4049-4031-9797-56185b3642d8

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_94.hex_f8.Def_GroundTheory_HeightsAndTheta_Theta_WeilBox
import Theorems.hex_cf.hex_e5.Thm_P2M_GroundTheory_Heights__Theta_continuous_dotProduct_right_f95f169b379b
import Theorems.hex_4a.hex_96.Thm_P2M_GroundTheory_Heights__Theta_continuous_char_comp_b200d50f3320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι]
variable [MeasurableSpace F] [BorelSpace F]
variable {ψ : AddChar F Circle}
variable (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution {f : (ι → F) → ℂ}
    (hf : f ∈ schwartzBruhatPi F ι) (y : ι → F) :
    Integrable (fun x => f x * (ψ (x ⬝ᵥ y) : ℂ)) (selfDualPi ι ψ) :=
  (hf.1.continuous.mul (continuous_char_comp hψ (continuous_dotProduct_right y))).integrable_of_hasCompactSupport
    hf.2.mul_right
end GroundTheory.Heights₂.Theta
