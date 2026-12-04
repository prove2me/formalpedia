-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsFin.hat_e_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:23.217151+00:00
-- url     : https://prove2.me/submissions/c0f6f0df-3849-4c65-98fe-8145d20ced80

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Theorems.hex_df.hex_95.Thm_Formalism_L2_SG_Pf_AllRowsFin_biInv_e
import Theorems.hex_6d.hex_19.Thm_Formalism_L2_SG_Pf_AllRowsFin_conv_hat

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
theorem _root_.solution (γ : G0g D.nd) : ∑ δ : G0g D.nd, hat hS X.B.e δ * hat hS X.B.e (δ⁻¹ * γ) = hat hS X.B.e γ := by
  rw [← conv_hat hS (biInv_e X) (biInv_e X), X.B.e_adm.2.1]
end Formalism.L2.SG.Pf.AllRowsFin
