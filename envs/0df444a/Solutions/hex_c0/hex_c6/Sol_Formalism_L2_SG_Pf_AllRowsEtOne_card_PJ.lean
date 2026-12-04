-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtOne.card_PJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:21:08.021173+00:00
-- url     : https://prove2.me/submissions/8e80fc53-1b6e-4ecb-8cca-e4c761b4bc98

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_5e.hex_83.Thm_Formalism_L2_SG_Pf_AllRowsKpp_jPred_iff
import Theorems.hex_98.hex_af.Thm_Formalism_L2_SG_Pf_AllRowsKpp_r_eq
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
open Classical
namespace Formalism.L2.SG.Pf.AllRowsEtOne
theorem _root_.solution (D : D7) (k : Fin 2) :
    ((Finset.univ.filter fun u : GL (Fin D.R.r) (ZMod (D.host.g k)) =>
      PJ D.R.k (D.R.m / 2 - 1) (u : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod (D.host.g k)))).card : ℂ) =
      (cJ D (D.host.g k) : ℂ) := by
  unfold cJ
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  congr 1
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun u => ?_)
  exact jPred_iff _ _ (r_eq D) _
end Formalism.L2.SG.Pf.AllRowsEtOne
