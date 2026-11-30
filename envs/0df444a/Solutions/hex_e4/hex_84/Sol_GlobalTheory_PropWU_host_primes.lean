-- Prove2me | solution 1 for GlobalTheory.PropWU.host_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:31:33.560552+00:00
-- url     : https://prove2.me/submissions/e0ecf53f-6dd5-42b4-a06c-e9a15fa48c0d

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubTwoDivLeSquarefreeLabelMass
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassRootsNotDistinctLe
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MassNotRootsAvoidLe
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassHasDivisorOfDegreeLe
import Definitions.hex_f6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassNoLargePrimeFactorLe
import Definitions.hex_30.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodSquarefreeLabelTuplesWeightGe
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvFiveLogLeSumInvPrimesStatement
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIdempotentLocalShareBadTuplesLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical
open GlobalTheory.BadShare
open GlobalTheory GlobalTheory.PropWU
namespace GlobalTheory.PropWU
theorem _root_.solution (D : Formalism.BasicNotions.D7) (k : Fin 2) (hr : 100 ≤ D.R.r) :
    D.host.q.Prime ∧ D.host.d.Prime ∧ D.host.q ≠ 2 ∧ D.host.d ≠ 2 ∧ D.host.q ≠ D.host.d ∧
      16 ≤ max D.host.q D.host.d ∧ 16 * D.host.q * D.host.d ∣ D.host.g k - 1 := by
  obtain ⟨hq, hd, hq8, hd16, -⟩ := D.host.hyp
  obtain ⟨hbq, hbd⟩ := D.host.qd_big
  have hc := D.ntypes.g_cond k
  have he := D.host.two_le_e
  have ht : 1 ≤ D.R.t := D.R.t_odd.pos
  have h400 : 400 ≤ 4 * D.R.t * D.R.r := by nlinarith
  refine ⟨hq, hd, by omega, by omega, by omega, by omega, ?_⟩
  have h1 : D.host.QS * D.host.q * D.host.d ∣ D.host.g k - 1 := by
    have := Nat.dvd_sub_mod (n := D.host.QS * D.host.q * D.host.d) (D.host.g k)
    rwa [hc] at this
  have h16 : 16 ∣ D.host.QS := (pow_dvd_pow 2 (show 4 ≤ D.R.e + 2 by omega)).trans D.host.tower_dvd
  exact (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right h16 _) _).trans h1
end GlobalTheory.PropWU
