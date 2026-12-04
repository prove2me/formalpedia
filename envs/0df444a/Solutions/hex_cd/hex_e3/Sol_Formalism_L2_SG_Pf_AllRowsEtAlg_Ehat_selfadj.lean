-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtAlg.Ehat_selfadj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:13.911626+00:00
-- url     : https://prove2.me/submissions/651a31eb-e7ba-4170-b009-587d5d42da31

import Mathlib
import Definitions.hex_fe.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsES
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Theorems.hex_18.hex_ec.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_Ehat_coeff
import Theorems.hex_7d.hex_77.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_hat_inv
import Theorems.hex_df.hex_95.Thm_Formalism_L2_SG_Pf_AllRowsFin_biInv_e
import Theorems.hex_c1.hex_ae.Thm_Formalism_L2_SG_Pf_AllRowsGA_conjA_coeff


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtAlg
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7} {X : HidaSetting D} (hS : Function.Surjective (rhoX X))
include hS
namespace Formalism.L2.SG.Pf.AllRowsEtAlg
theorem _root_.solution : conjA (Ehat hS) = Ehat hS := by
  apply MonoidAlgebra.ext
  ext γ
  rw [conjA_coeff, Ehat_coeff hS, Ehat_coeff hS, hat_inv hS (biInv_e X) X.B.e_adm.2.2.1 γ, star_star]
end Formalism.L2.SG.Pf.AllRowsEtAlg
