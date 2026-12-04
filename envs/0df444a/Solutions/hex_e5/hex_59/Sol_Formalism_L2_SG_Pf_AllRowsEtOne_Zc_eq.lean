-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtOne.Zc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:40:16.320703+00:00
-- url     : https://prove2.me/submissions/ded25d20-52a0-4d6a-8010-f96a3dddbc12

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
import Theorems.hex_c0.hex_c6.Thm_Formalism_L2_SG_Pf_AllRowsEtOne_card_PJ
import Theorems.hex_2e.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_AllRowsEtOne_phiJ_one__bdd7eb020a55
import Theorems.hex_8f.hex_b9.Thm_Formalism_L2_SG_Pf_AllRowsKpp_jPred_one
import Theorems.hex_9c.hex_66.Thm_Formalism_L2_SG_Pf_AllRowsWt_eJ_coeff
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtOne
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsWt
variable {D : D7} {X : HidaSetting D}
variable (hS : Function.Surjective (rhoX X))
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)
namespace Formalism.L2.SG.Pf.AllRowsEtOne
theorem _root_.solution (k : Fin 2) : Zc ψ₀ k = (((cJ D (D.host.g k) : ℝ)⁻¹ : ℝ) : ℂ) := by
  classical
  unfold Zc
  show (eJ (D.host.g k) D.R.r D.R.k (D.R.m / 2 - 1) (ψ₀ k)).coeff 1 = _
  rw [eJ_coeff, if_pos (by rw [Units.val_one]; exact jPred_one _ _), card_PJ, Units.val_one, phiJ_one',
    AddChar.map_zero_eq_one, inv_one]
  push_cast
  ring
end Formalism.L2.SG.Pf.AllRowsEtOne
