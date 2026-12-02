-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pa_Xp_le_Xpp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:15:54.97881+00:00
-- url     : https://prove2.me/submissions/b7ec4241-94cf-49ad-9653-a9401b6cb54f

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_d8.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_Xpp_eq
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
theorem _root_.solution (s : Scale) (n : ℕ) (hn : (1 : ℝ) ≤ n) : s.X' ≤ s.X'' n := by
  obtain ⟨hx, -, ha, hX, -⟩ := Lnk.sc_pos s
  rw [pa_Xpp_eq s n hn]
  have h1 : 1 ≤ s.x * n := by nlinarith [s.one_lt_alt]
  nlinarith
end Formalism.L2.GlobalTheoryTheory.Loss
