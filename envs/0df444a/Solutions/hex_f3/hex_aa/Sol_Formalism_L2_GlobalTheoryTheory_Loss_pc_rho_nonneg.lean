-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pc_rho_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:41:48.070679+00:00
-- url     : https://prove2.me/submissions/bcce079e-ec2d-4dee-af56-f301f118bac2

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_e4.hex_c4.Thm_Formalism_MainNotions_Lnk_one_le_b
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (hK : K.Nonneg) (L : SizeData₂ D) : 0 ≤ G.rhoB D K L.sc := by
  obtain ⟨hx, hb, ha, hX, hb'⟩ := Lnk.sc_pos L.sc
  have h1 : 0 ≤ K.La := hK.1
  have h2 : 0 ≤ K.rho := hK.2.1
  have h2' : 0 ≤ K.CN := hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlx : 0 ≤ Real.log L.sc.x := Real.log_nonneg L.sc.one_lt_alt.le
  have hb1 := Lnk.one_le_b L.sc
  have ha1 : 1 ≤ L.sc.a := by
    unfold Scale.a
    have := L.sc.one_lt_alt
    nlinarith
  have hlog : 0 ≤ Real.log L.sc.a := Real.log_nonneg ha1
  have hLa : 0 ≤ G.La K L.sc := by
    unfold G.La
    positivity
  have hd : 0 ≤ L.sc.delta1 := by
    unfold Scale.delta1
    positivity
  have hN : 0 ≤ G.Nstar D L.sc := by
    unfold G.Nstar
    positivity
  have hxe : 0 ≤ L.sc.x ^ L.sc.eps := Real.rpow_nonneg hx.le _
  unfold G.rhoB
  positivity
end Formalism.L2.GlobalTheoryTheory.Loss
