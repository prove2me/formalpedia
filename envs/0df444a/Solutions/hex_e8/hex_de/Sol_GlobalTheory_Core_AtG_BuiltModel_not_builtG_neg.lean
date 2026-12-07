-- Prove2me | solution 1 for GlobalTheory.Core.AtG.BuiltModel.not_builtG_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:38.168781+00:00
-- url     : https://prove2.me/submissions/d20ae026-8829-4550-ab4a-8849f4f278f1

import Mathlib
import Definitions.hex_dd.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltGIntro
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsBuiltAndNot
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_Core_AtG_BuiltModel_cong
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_33.hex_cc.Thm_Formalism_HC_HostRaw_sixteen_dvd_QS
import Theorems.hex_ab.hex_78.Thm_Formalism_L2_Col_Primes_natCast_dvd_intCast
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_83.hex_a2.Thm_GlobalTheory_MemLoc_TAct_cong
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AtG GlobalTheory.Core.AtG.BuiltModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre}
namespace GlobalTheory.Core.AtG.BuiltModel
theorem _root_.solution {D : D7} {EX : ErrX D} (h : BuiltG D EX) : ¬ BuiltG D (negG EX) := fun h' => by
  have h1 := cong h 0
  have h2 : ((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E) ∣ -EX.piG 0 - 1 := cong h' 0
  have h3 : ((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E) ∣ ((-2 : ℤ) : 𝓞 D.host.E) := by
    have := dvd_add h1 h2
    convert this using 1
    push_cast
    ring
  have h4 := Primes.natCast_dvd_intCast h3
  have h5 : (4 : ℤ) ∣ -2 := dvd_trans (by
    exact_mod_cast (((by decide : 4 ∣ 16).trans D.host.sixteen_dvd_QS).mul_right D.host.q).mul_right D.host.d) h4
  omega
end GlobalTheory.Core.AtG.BuiltModel
