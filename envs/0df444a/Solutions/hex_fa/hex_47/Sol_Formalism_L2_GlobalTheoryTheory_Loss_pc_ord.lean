-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pc_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:55:27.042177+00:00
-- url     : https://prove2.me/submissions/21bc6b30-efd8-4695-98d3-7bf4e500cadb

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_15.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_ord_cast
import Theorems.hex_db.hex_bf.Thm_Formalism_MainNotions_J_two_readings_of_Frobenius
import Theorems.hex_d7.hex_a1.Thm_Formalism_MainNotions_UnusedSlot33_PrimeReciprocalSums_hOf_ord
import Theorems.hex_05.hex_c2.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_orderOf_iotaH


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
variable {X K Cr}
variable (X K Cr)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (D : D7) (p : ℕ) (hpp : p.Prime) (hc0 : G.IsResidueClassZero D p) :
    ∃ hl : Nat.Coprime p (4 * 2 ^ D.R.e), orderOf (Formalism.RankGapBounds.LocalQuadraticParts.hOf D.R.e p hl) = addOrderOf (D.R.h (G.hP D p)) := by
  obtain ⟨h2, hh⟩ := J.two_readings_of_Frobenius D p hpp hc0
  have hl2 : Nat.Coprime p 2 := (Nat.coprime_primes hpp Nat.prime_two).2 h2
  have hN : 2 ^ (D.R.e + 2) = 4 * 2 ^ D.R.e := by ring
  have hl : Nat.Coprime p (4 * 2 ^ D.R.e) := by
    rw [← hN]; exact Nat.Coprime.pow_right _ hl2
  refine ⟨hl, ?_⟩
  rw [hh, addOrderOf_ofMul_eq_orderOf, UnusedSlot33.SlopeTestRemainingChoices.orderOf_iotaH]
  have := UnusedSlot33.PrimeReciprocalSums.hOf_ord D.R.e p hl2
  unfold GlobalTheoryTheory.ordH at this
  rw [this]
  exact (pc_ord_cast hN p _ hl).symm
end Formalism.L2.GlobalTheoryTheory.Loss
