-- Prove2me | solution 1 for GlobalTheory.LocM.locAt_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:19:21.43878+00:00
-- url     : https://prove2.me/submissions/9a6807b2-e392-4210-b090-6508c600afea

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Definitions.hex_97.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RankOneBaseWeightEqCmTheta
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
import Definitions.hex_32.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocExtANat
import Definitions.hex_6e.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocStOfLoc
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ}
variable {S : Sig A N j} {κ : Lv A}
namespace GlobalTheory.LocM
theorem _root_.solution (F : StFam S κ) (cts : Ats S κ) (p : ℕ) [hp : Fact p.Prime] : locAt F cts p = primeAt F cts p :=
  dif_pos hp.out
end GlobalTheory.LocM
