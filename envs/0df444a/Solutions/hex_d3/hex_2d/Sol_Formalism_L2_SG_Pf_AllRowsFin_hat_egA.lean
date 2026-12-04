-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsFin.hat_egA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:17:04.98781+00:00
-- url     : https://prove2.me/submissions/6dba2986-f6cb-4026-a12d-975b3d7f817c

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Theorems.hex_b3.hex_14.Thm_Formalism_L2_SG_Pf_AllRowsFin_V_ne
import Theorems.hex_f1.hex_f4.Thm_Formalism_L2_SG_Pf_AllRowsFin_rho_sec
import Theorems.hex_40.hex_46.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_egA_rhoX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsFin
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsConv
variable {D : D7} (X : HidaSetting D)
variable {X} (hS : Function.Surjective (rhoX X))
include hS
namespace Formalism.L2.SG.Pf.AllRowsFin
theorem _root_.solution (a : MonoidAlgebra ℂ (G0g D.nd)) (ha : ∀ γ P : G0g D.nd, a.coeff (P⁻¹ * γ * P) = a.coeff γ)
    (γ : G0g D.nd) : hat hS (egA X a) γ = a.coeff γ := by
  unfold hat
  rw [egA_rhoX (X := X) a ha, rho_sec]
  show (V X : ℂ) * (a.coeff γ / (V X : ℂ)) = a.coeff γ
  field_simp [V_ne X]
end Formalism.L2.SG.Pf.AllRowsFin
