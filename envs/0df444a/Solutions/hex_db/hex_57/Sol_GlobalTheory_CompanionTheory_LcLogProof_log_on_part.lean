-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LcLogProof.log_on_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T17:13:26.9266+00:00
-- url     : https://prove2.me/submissions/00221a73-5caa-4e0a-a93d-2b98f4a94099

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_9b.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdemMulEqZero
import Theorems.hex_20.hex_e8.Thm_GlobalTheory_CompanionTheory_LcLogProof_mul_pow_congr
import Theorems.hex_b0.hex_40.Thm_GlobalTheory_CompanionTheory_LcLogProof_isLog_pow
import Theorems.hex_91.hex_ea.Thm_GlobalTheory_CompanionTheory_LcLogProof_natCast_q
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcLogProof
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LcLogProof
theorem _root_.solution (hEx : LogEx) (hMul : LogMul) (hEps : LogEps) (A : PAlg l) (n : ℕ) {η u c : A.A} {v : ℕ}
    (hη : η ^ l ^ n = A.s (epsilon l)) (hz : A.sharp η ^ l ^ n = 1) (hc : IsIdempotentElem c)
    (hE : A.sharp c * (A.sharp u - A.sharp η ^ v) = 0) {y : A.Acr n}
    (h1 : A.th (WittVector.teichmuller l (u ^ l ^ n)) = 1)
    (hy : IsLog A n (WittVector.teichmuller l (u ^ l ^ n)) y) :
    A.toAcr n (WittVector.teichmuller l c) * y = A.toAcr n (WittVector.teichmuller l c) * ((v : A.Acr n) *
      A.cris n (ACris.periodT (untilt_epsilon (p := l)))) := by
  have hq : 1 ≤ l ^ n := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  obtain ⟨m, hm⟩ : ∃ m, m + v = l ^ n * v := ⟨(l ^ n - 1) * v, by
    rw [Nat.sub_mul, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hq)⟩
  set E : A.W := WittVector.teichmuller l c with hEdef
  set U : A.W := WittVector.teichmuller l u with hU
  set N : A.W := WittVector.teichmuller l η with hN
  have hEi : E * E = E := by rw [hEdef, ← map_mul, hc.eq]
  have hthE : A.th E = A.sharp c := rfl
  have hthU : A.th U = A.sharp u := rfl
  have hthN : A.th N = A.sharp η := rfl

  have hw1 : A.th (E * U * N ^ m + (1 - E)) = 1 := by
    have e1 : A.sharp η ^ (m + v) = 1 := by rw [hm, pow_mul, hz, one_pow]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hthE, hthU, hthN]
    rw [pow_add] at e1
    linear_combination A.sharp η ^ m * hE + A.sharp c * e1
  obtain ⟨yw, hyw⟩ := (hEx l A n).1 _ hw1
  have hwq := isLog_pow hEx hMul A n hw1 hyw (l ^ n)
  rw [natCast_q, zero_mul] at hwq

  have hε1 : A.th (WittVector.teichmuller l (A.s (epsilon l))) = 1 := by
    rw [← hη]; exact (map_pow A.sharp η (l ^ n)).trans hz
  have hεm := isLog_pow hEx hMul A n hε1 (hEps l A n) m
  have hprod := hMul l A n _ _ _ _ h1 (by rw [map_pow, hε1, one_pow]) hy hεm
  have hid : E * (E * U * N ^ m + (1 - E)) ^ l ^ n =
      E * (WittVector.teichmuller l (u ^ l ^ n) * WittVector.teichmuller l (A.s (epsilon l)) ^ m) := by
    have h2 : E * (E * U * N ^ m + (1 - E)) = E * (U * N ^ m) := by
      linear_combination (U * N ^ m - 1) * hEi
    rw [mul_pow_congr h2, ← hη, map_pow, map_pow, ← hU, ← hN, mul_pow, ← pow_mul, ← pow_mul, mul_comm m]
  have key := (hEx l A n).2.2 E _ _ _ _ (show IsIdempotentElem E from hEi) hid hwq hprod
  have hm' : (m : A.Acr n) + (v : A.Acr n) = 0 := by
    have := congrArg (Nat.cast : ℕ → A.Acr n) hm
    rw [Nat.cast_add, Nat.cast_mul, natCast_q, zero_mul] at this
    exact this
  linear_combination (-1 : A.Acr n) * key + (A.toAcr n E * A.cris n (ACris.periodT (untilt_epsilon (p := l)))) * (-hm')
end GlobalTheory.CompanionTheory.LcLogProof
