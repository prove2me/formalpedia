-- Prove2me | solution 1 for CountingLinExt33.deadline_dp_time
-- status  : ACCEPTED   (prove)
-- author  : @ogiekako
-- created : 2026-12-01T14:53:56.993558+00:00
-- url     : https://prove2.me/submissions/d895e4fe-0c7c-431a-bf04-b840465d2d91

import Mathlib
import Definitions.hex_51.hex_46.Def_CountingLinExt33_OddBankDP
import Theorems.hex_15.hex_18.Thm_CountingLinExt33_lemma_3
import Theorems.hex_7e.hex_6a.Thm_CountingLinExt33_neighborhood_split
import Theorems.hex_c5.hex_0a.Thm_CountingLinExt33_state_count
import Theorems.hex_67.hex_fd.Thm_CountingLinExt33_binomial_chain
import Theorems.hex_a9.hex_7b.Thm_CountingLinExt33_countsInStarTime_of_time_only

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Proof of `CountingLinExt33.deadline_dp_time` (`Solutions/DeadlineDPTimeMain.lean`)

Combines Proved `lemma_3`, `OddBankDP.twoStageProg`, `OddBankDP.postInnerProg`,
Proved `neighborhood_split`, `state_count`, `binomial_chain`, and `countsInStarTime_of_time_only`
to prove `CountingLinExt33.deadline_dp_time`.
-/

namespace DeadlineDPTimeMain

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP DeadlineDPRAM OrderPrep DualizeAndDP OddBankDP
open scoped Classical

/-! ## Helper Lemmas -/

lemma nat_add_two_le_two_pow (n : ℕ) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

lemma logLen_valBound_le (n : ℕ) : logLen (valBound n) ≤ 40 * (n + 1) ^ 2 := by
  unfold logLen valBound
  have hpow : (n + 2) ^ (3 * n + 8) ≤ 2 ^ ((n + 1) * (3 * n + 8)) := by
    calc (n + 2) ^ (3 * n + 8) ≤ (2 ^ (n + 1)) ^ (3 * n + 8) :=
          Nat.pow_le_pow_left (nat_add_two_le_two_pow n) _
      _ = 2 ^ ((n + 1) * (3 * n + 8)) := (Nat.pow_mul 2 (n + 1) (3 * n + 8)).symm
  have hlt : 10000 * (n + 2) ^ (3 * n + 8) < 2 ^ ((n + 1) * (3 * n + 8) + 14) := by
    have h1 : 2 ^ ((n + 1) * (3 * n + 8) + 14) = 2 ^ ((n + 1) * (3 * n + 8)) * 2 ^ 14 := by
      rw [Nat.pow_add]
    have h2 : 1 ≤ 2 ^ ((n + 1) * (3 * n + 8)) := Nat.one_le_two_pow
    have h3 : 2 ^ 14 = 16384 := by decide
    nlinarith
  have hsz : Nat.size (10000 * (n + 2) ^ (3 * n + 8)) ≤ (n + 1) * (3 * n + 8) + 14 :=
    Nat.size_le.mpr hlt
  have hquad : (n + 1) * (3 * n + 8) + 15 ≤ 40 * (n + 1) ^ 2 := by nlinarith
  omega

lemma comparability_dualOrder {n : ℕ} (P : PartialOrder (Fin n)) :
    comparability (dualOrder P) = comparability P := by
  ext u v
  simp only [comparability, dualOrder]
  exact or_comm

lemma outputIs_indicator_getD {n : ℕ} {B : Finset (Fin n)} {rest : List ℕ} {mem : ℕ → ℕ}
    (hout : OutputIs mem (indicator B ++ rest)) (v : Fin n) :
    mem v.val = if v ∈ B then 1 else 0 := by
  have hvlt : v.val < (indicator B).length := by simp [indicator]
  have hlt : v.val < (indicator B ++ rest).length := by
    rw [List.length_append]; omega
  rw [hout v.val hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left hvlt]
  unfold indicator
  simp [List.getElem?_eq_getElem, v.isLt]

lemma maxAntichain_neighbors {n : ℕ} {P : PartialOrder (Fin n)} {B : Finset (Fin n)}
    (hmax : IsMaximumAntichain P B) :
    graphNeighbors (comparability P) B = Finset.univ \ B := by
  ext x
  simp only [graphNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨b, hbB, hadj⟩ hxB
    rcases hadj with hlt | hlt
    · exact hmax.1 b hbB x hxB hlt
    · exact hmax.1 x hxB b hbB hlt
  · intro hxB
    by_contra hno
    push_neg at hno
    have hant : Antichain P (insert x B) := by
      intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | huB <;> rcases hv with rfl | hvB
      · exact @lt_irrefl _ P.toPreorder _ huv
      · exact hno v hvB (Or.inr huv)
      · exact hno u huB (Or.inl huv)
      · exact hmax.1 u huB v hvB huv
    have hle : (insert x B).card ≤ width P := by
      unfold width
      exact Finset.le_sup (f := Finset.card) (by simp [hant])
    rw [Finset.card_insert_of_notMem hxB, hmax.2] at hle
    omega

lemma width_le_n {n : ℕ} (P : PartialOrder (Fin n)) : width P ≤ n := by
  unfold width
  apply Finset.sup_le
  intro s _
  have := Finset.card_le_univ s
  simpa using this

lemma totalStates_le_of_maxAntichain {n : ℕ} {P P' : PartialOrder (Fin n)} {B : Finset (Fin n)}
    (hP' : P' = P ∨ P' = dualOrder P)
    (hmax : IsMaximumAntichain P B)
    (hcard : 2 * (upperCore P' B).card ≤ (lowerCore P' B).card + (upperCore P' B).card) :
    totalStates P' B ≤ (n + 1) * (2 ^ (n - width P) * Nat.choose n (n - width P)) := by
  have hcomp : comparability P' = comparability P := by
    rcases hP' with rfl | rfl
    · rfl
    · exact comparability_dualOrder P
  have hB' : Antichain P' B := by
    rcases hP' with rfl | rfl
    · exact hmax.1
    · exact (duality n P B).2.1.mpr hmax.1
  let R := graphNeighbors (comparability P') B
  have hR_eq : R = Finset.univ \ B := by
    dsimp only [R]; rw [hcomp]; exact maxAntichain_neighbors hmax
  have hC_eq : (Finset.univ \ (B ∪ R) : Finset (Fin n)) = ∅ := by
    rw [hR_eq]; ext x; simp
  have hsp : IsStarPartition (comparability P') ∅ ∅ := ⟨by simp, by simp, by simp⟩
  have hsc := (state_count n P' B R ∅ hB' rfl hC_eq.symm ∅ hsp).2
  have hbip : blockIdealProduct P' ∅ = 1 := by simp [blockIdealProduct]
  rw [hbip, mul_one] at hsc
  have hns := neighborhood_split n P' B hB'
  have hR_card_split : R.card = (lowerCore P' B).card + (upperCore P' B).card := by
    dsimp only [R]; rw [← hns.2.1, Finset.card_union_of_disjoint hns.2.2]
  have hR_card : R.card = n - width P := by
    rw [hR_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hmax.2]
  have hBR_eq : B.card + R.card = n := by
    have := width_le_n P
    rw [hmax.2, hR_card]; omega
  have hbc := (binomial_chain n B.card R.card (upperCore P' B).card (by omega) (by omega)).2.2
  have hbc1 := (binomial_chain n B.card R.card (upperCore P' B).card (by omega) (by omega)).1
  have hch_le : Nat.choose (B.card + 2 * (upperCore P' B).card + 1) (2 * (upperCore P' B).card + 1) ≤
      (n + 1) * Nat.choose n (n - width P) := by
    calc Nat.choose (B.card + 2 * (upperCore P' B).card + 1) (2 * (upperCore P' B).card + 1)
        ≤ Nat.choose (B.card + R.card + 1) (R.card + 1) := hbc1
      _ ≤ (n + 1) * Nat.choose (B.card + R.card) R.card := hbc
      _ = (n + 1) * Nat.choose n (n - width P) := by rw [hBR_eq, hR_card]
  calc totalStates P' B
      ≤ 2 ^ R.card * Nat.choose (B.card + 2 * (upperCore P' B).card + 1) (2 * (upperCore P' B).card + 1) := hsc
    _ ≤ 2 ^ (n - width P) * ((n + 1) * Nat.choose n (n - width P)) := by
        rw [hR_card]; exact Nat.mul_le_mul_left _ hch_le
    _ = (n + 1) * (2 ^ (n - width P) * Nat.choose n (n - width P)) := by ring

/-! ## Main Theorem Proof -/

def preDeadlineDP : Stmt :=
  .seq progSaveOrderToOdd (.seq progCopyOddToEven progShiftOddToQuadOdd)

lemma preDeadlineDP_len : preDeadlineDP.len = 127 := by
  simp only [preDeadlineDP, Stmt.len, progSaveOrderToOdd_len, progCopyOddToEven_len, progShiftOddToQuadOdd_len]

lemma extensionCount_le_valBound' {n : ℕ} (P : PartialOrder (Fin n)) :
    extensionCount P ≤ valBound n := by
  have h1 : extensionCount P ≤ Nat.factorial n := by
    unfold extensionCount
    have hsub : (@FCP.Order.LinearExtensions (Fin n) _ P) ⊆ Set.univ := Set.subset_univ _
    calc (@FCP.Order.LinearExtensions (Fin n) _ P).ncard
        ≤ (Set.univ : Set (Fin n ≃ Fin (Fintype.card (Fin n)))).ncard := Set.ncard_le_ncard hsub Set.finite_univ
      _ = Nat.card (Fin n ≃ Fin (Fintype.card (Fin n))) := Set.ncard_univ _
      _ = Fintype.card (Fin n ≃ Fin (Fintype.card (Fin n))) := Nat.card_eq_fintype_card
      _ = Nat.factorial n := by simpa using (Fintype.card_perm (α := Fin n)).trans (by simp)
  have h2 : ∀ k, Nat.factorial k ≤ (k + 2) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      calc Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := rfl
        _ ≤ (m + 3) * (m + 2) ^ m := Nat.mul_le_mul (by omega) ih
        _ ≤ (m + 3) * (m + 3) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m)
        _ = (m + 3) ^ (m + 1) := by rw [pow_succ']
  have h2n := h2 n
  have h3 : (n + 2) ^ n ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold valBound; omega

theorem deadline_dp_time_proved :
    CountsInStarTime (fun n P => 2 * (n - width P) < n)
      (fun n P => (2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ)) := by
  apply countsInStarTime_of_time_only
  · intro n P _
    have hch : 1 ≤ Nat.choose n (n - width P) :=
      Nat.choose_pos (Nat.sub_le n (width P))
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - width P) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Nat.choose n (n - width P) : ℝ) := by exact_mod_cast hch
    nlinarith
  · rcases CountingLinExt33.lemma_3 with ⟨prog3, c3, d3, h3⟩
    let prog := twoStageProg preDeadlineDP progCopyEvenBToOddTmpB prog3 postInnerProg
    let midBase := preDeadlineDP.len + 1
    let endBase := midBase + progCopyEvenBToOddTmpB.len + 1
    let base1 := endBase + 2
    let base2 := base1 + 4 * prog3.length + 1
    let cf1 := RAMReloc.costFactor base1 prog3.length
    let cf2 := RAMReloc.costFactor base2 postInnerProg.length
    let d := max d3 10
    let c := 1000000000 + cf1 * (c3 + 10) + cf2 * 5000000 +
        logLen base1 + logLen midBase + logLen base2 + logLen endBase
    refine ⟨prog, c, d, ?_⟩
    intro n P a hval _hdom
    have h2M := valBound_ge_2M n
    have hlogVB := logLen_valBound_le n
    have hlogEC : logLen (extensionCount P) ≤ 40 * (n + 1) ^ 2 :=
      le_trans (logLen_mono (extensionCount_le_valBound' P)) hlogVB
    -- 1. Execute `preDeadlineDP`
    have hc_pre := twoStage_contains_pre preDeadlineDP progCopyEvenBToOddTmpB prog3 postInnerProg
    rcases hoare_saveOrderToOdd (P_prog := prog) (base := 0) a (by omega)
        hc_pre.seq_left (inputMem (encodeOrder a)) rfl with
      ⟨m1, t1, ht1, e1, hm1B, hm1Odd, hm1Ev0, _⟩
    rcases hoare_copyOddToEven (P_prog := prog) (base := 72) a (m0 := m1) (by omega)
        (by simpa [progSaveOrderToOdd_len] using hc_pre.seq_right.seq_left) m1 ⟨hm1B, hm1Odd, hm1Ev0, fun _ => rfl⟩ with
      ⟨m2, t2, ht2, e2, hm2B, hm2BM, hm2Odd⟩
    have hm2Odd_ord : ∀ k < 2 + n * n, m2 (2 * k + 65) = inputMem (encodeOrder a) k := fun k hk => by
      rw [hm2Odd (2 * k + 65) (by omega) (by omega)]; exact hm1Odd k hk
    rcases hoare_shiftOddToQuadOdd (P_prog := prog) (base := 97) a (m0 := m2) (by omega)
        (by simpa [progSaveOrderToOdd_len, progCopyOddToEven_len] using hc_pre.seq_right.seq_right)
        m2 ⟨hm2B, hm2Odd_ord, fun _ => rfl⟩ with
      ⟨m3, t3, ht3, e3, hm3B, hm3Quad, hm3Ev⟩
    have ePre : Exec prog 0 preDeadlineDP.len (valBound n) (inputMem (encodeOrder a)) m3 (t1 + (t2 + t3)) := by
      have e23 := e2.seq (by convert e3 using 1; simp [progCopyOddToEven_len])
      convert e1.seq (by convert e23 using 1; simp [progSaveOrderToOdd_len]) using 1
      simp [preDeadlineDP, Stmt.len, progSaveOrderToOdd_len, progCopyOddToEven_len, progShiftOddToQuadOdd_len]
    have htPre : t1 + (t2 + t3) ≤ 40 * n * n + 20 * n + 230 := by clear * - ht1 ht2 ht3; nlinarith
    have hbm3 : RAMReloc.BankMatchOff 20 (inputMem (encodeOrder a)) m3 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hm3Ev 0 (Or.inl rfl)]; exact hm2BM.1
      · rw [hm3Ev 2 (Or.inr (Or.inl rfl))]; exact hm2BM.2.1
      · intro r
        rw [hm3Ev (RAMReloc.physOff 20 r) (Or.inr (Or.inr ⟨by unfold RAMReloc.physOff; omega, by unfold RAMReloc.physOff; omega⟩))]
        exact hm2BM.2.2 r
    -- 2. Apply `haltsWithin_twoStage`
    have hSub1 := (h3 n P a hval).1
    let B_exp := 2 ^ (n - width P) * Nat.choose n (n - width P)
    let sub2Budget := ((1 + (n + 1) * B_exp) *
        (17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800)) * (8 * logLen (valBound n))
    have hts := haltsWithin_twoStage
      (pre := preDeadlineDP) (mid := progCopyEvenBToOddTmpB) (sub1 := prog3) (sub2 := postInnerProg)
      (tMid := 16 * n + 30) (sub2Budget := sub2Budget) (ans := extensionCount P)
      ePre hbm3 hSub1 (by
        intro m4 sub1Out hbm4 hQ1 hPres1
        rcases hQ1 with ⟨B, ch, hout, hmax, _, _⟩
        have hm4_151 : m4 151 = n := by
          rw [hPres1 151 (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          have := hm3Quad 0 (by omega)
          simpa [encodeOrder_getD_zero] using this
        have hm4_B : ∀ v : Fin n, m4 (2 * v.val + 20) = if v ∈ B then 1 else 0 := fun v => by
          have := hbm4.2.2 v.val
          unfold RAMReloc.physOff at this
          rw [this]
          exact outputIs_indicator_getD hout v
        have hm4_Od : ∀ r, m4 (2 * r + 21) ≤ valBound n := fun r => by
          rw [hPres1 (2 * r + 21) (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          exact hm3B (2 * r + 21)
        rcases hoare_copyEvenBToOddTmpB (P_prog := prog) (base := preDeadlineDP.len + 1) (B := B) (m0 := m4)
            (by rw [preDeadlineDP_len]; omega)
            (twoStage_contains_mid preDeadlineDP progCopyEvenBToOddTmpB prog3 postInnerProg)
            m4 ⟨hm4_151, hm4_B, hm4_Od, fun _ => rfl⟩ with
          ⟨m5, tMid', htMid', eMid, hm5_0, hm5_2, hm5_Od, hm5_tmpB, hm5_Fr⟩
        let vmem : ℕ → ℕ := fun r => m5 (2 * r + 21)
        have hbm5 : RAMReloc.BankMatchOff 21 vmem m5 := ⟨hm5_0, hm5_2, fun _ => rfl⟩
        have hvOrd : ∀ k < 2 + n * n, vmem (2 * k + 65) = inputMem (encodeOrder a) k := fun k hk => by
          dsimp only [vmem]
          have haddr : 2 * (2 * k + 65) + 21 = 4 * k + 151 := by ring
          rw [haddr, hm5_Fr (4 * k + 151) (by omega) (by omega) (fun v => by unfold tmpB tmpBase; nlinarith),
              hPres1 (4 * k + 151) (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          exact hm3Quad k hk
        rcases haltsWithin_postInnerProg a hval hmax.1 hm5_Od hvOrd hm5_tmpB with
          ⟨P', hP'_or, hP'_card, hSub2_raw⟩
        have hts_le : totalStates P' B ≤ (n + 1) * B_exp :=
          totalStates_le_of_maxAntichain hP'_or hmax hP'_card
        have hSub2 : HaltsWithin postInnerProg vmem sub2Budget (fun m => m 0 = extensionCount P) := by
          rcases hSub2_raw with ⟨t, hh, hc, hq⟩
          refine ⟨t, hh, le_trans hc (Nat.mul_le_mul_right _ ?_), hq⟩
          unfold postInnerSteps
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hts_le 1)
        exact ⟨m5, vmem, tMid', htMid', eMid, hbm5, hSub2⟩)
    -- 3. Bound the total cost by `⌊polyBound c d n * B_exp⌋₊`
    rcases hts with ⟨t_tot, hh_tot, hc_tot, hq_tot⟩
    refine ⟨t_tot, hh_tot, le_trans hc_tot ?_, hq_tot⟩
    have hB_pos : 1 ≤ B_exp := by
      dsimp only [B_exp]
      have h1 : 1 ≤ 2 ^ (n - width P) := Nat.one_le_two_pow
      have h2 : 1 ≤ Nat.choose n (n - width P) := Nat.choose_pos (Nat.sub_le n (width P))
      exact Nat.mul_pos h1 h2
    have hnp : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow_le : ∀ k ≤ d, (n + 1) ^ k ≤ (n + 1) ^ d := fun k hk => Nat.pow_le_pow_right hnp hk
    have h1d : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) hnp
    have hn1_d : (n + 1) ^ 10 ≤ (n + 1) ^ d := hpow_le 10 (le_max_right _ _)
    have hd3_d : (n + 1) ^ d3 ≤ (n + 1) ^ d := hpow_le d3 (le_max_left _ _)
    have hfloor_c3 : ⌊polyBound c3 d3 n⌋₊ ≤ c3 * (n + 1) ^ d := by
      have hcast : ((c3 * (n + 1) ^ d3 : ℕ) : ℝ) = polyBound c3 d3 n := by
        unfold polyBound; push_cast; ring
      rw [← hcast, Nat.floor_natCast]
      exact Nat.mul_le_mul_left c3 hd3_d
    have hlog0 : logLen 0 = 1 := by decide
    have hlog21 : logLen 21 = 6 := by decide
    have hpre_cost : (t1 + (t2 + t3)) * (8 * logLen (valBound n)) ≤ 100000 * (n + 1) ^ 4 := by
      have h1 : t1 + (t2 + t3) ≤ 250 * (n + 1) ^ 2 := by nlinarith
      calc (t1 + (t2 + t3)) * (8 * logLen (valBound n))
          ≤ (250 * (n + 1) ^ 2) * (8 * (40 * (n + 1) ^ 2)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 hlogVB)
        _ = 80000 * (n + 1) ^ 4 := by ring
        _ ≤ 100000 * (n + 1) ^ 4 := by omega
    have hmid_cost : (16 * n + 30) * (8 * logLen (valBound n)) ≤ 100000 * (n + 1) ^ 4 := by
      have h1 : 16 * n + 30 ≤ 30 * (n + 1) ^ 2 := by nlinarith
      calc (16 * n + 30) * (8 * logLen (valBound n))
          ≤ (30 * (n + 1) ^ 2) * (8 * (40 * (n + 1) ^ 2)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 hlogVB)
        _ = 9600 * (n + 1) ^ 4 := by ring
        _ ≤ 100000 * (n + 1) ^ 4 := by omega
    have hsub2_cost : sub2Budget + 1 ≤ 4000000 * (n + 1) ^ 8 * B_exp := by
      dsimp only [sub2Budget]
      have hpoly : 17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800 ≤
          5000 * (n + 1) ^ 5 := by
        have : n ^ 2 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 2) (Nat.pow_le_pow_right hnp (by omega))
        have : n ^ 3 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 3) (Nat.pow_le_pow_right hnp (by omega))
        have : n ^ 4 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 4) (Nat.pow_le_pow_right hnp (by omega))
        have : n ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ n) 5
        have : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 (n + 1) hnp
        have : n ≤ (n + 1) ^ 5 := le_trans (Nat.le_succ n) (le_self_pow₀ (by omega) (by omega))
        omega
      have h1 : 1 + (n + 1) * B_exp ≤ 2 * (n + 1) * B_exp := by
        have : 1 ≤ (n + 1) * B_exp := Nat.mul_pos hnp hB_pos
        have : 2 * (n + 1) * B_exp = 2 * ((n + 1) * B_exp) := by ring
        omega
      have hprod : (1 + (n + 1) * B_exp) * (17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800) *
          (8 * logLen (valBound n)) ≤ (2 * (n + 1) * B_exp) * (5000 * (n + 1) ^ 5) * (8 * (40 * (n + 1) ^ 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 hpoly) (Nat.mul_le_mul_left 8 hlogVB)
      have hring : (2 * (n + 1) * B_exp) * (5000 * (n + 1) ^ 5) * (8 * (40 * (n + 1) ^ 2)) =
          3200000 * (n + 1) ^ 8 * B_exp := by ring
      have h8pos : 1 ≤ (n + 1) ^ 8 * B_exp := Nat.mul_pos (Nat.one_le_pow 8 (n + 1) hnp) hB_pos
      have h32 : 3200000 * (n + 1) ^ 8 * B_exp = 3200000 * ((n + 1) ^ 8 * B_exp) := by ring
      have h40 : 4000000 * (n + 1) ^ 8 * B_exp = 4000000 * ((n + 1) ^ 8 * B_exp) := by ring
      omega
    have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ d := hpow_le 2 (by omega)
    have hpow4 : (n + 1) ^ 4 ≤ (n + 1) ^ d := hpow_le 4 (by omega)
    have hpow8 : (n + 1) ^ 8 ≤ (n + 1) ^ d := hpow_le 8 (by omega)
    have h1_le_dB : 1 ≤ (n + 1) ^ d * B_exp := Nat.mul_pos h1d hB_pos
    have hsub1_le : cf1 * (⌊polyBound c3 d3 n⌋₊ + 1) ≤ cf1 * (c3 + 1) * (n + 1) ^ d * B_exp := by
      calc cf1 * (⌊polyBound c3 d3 n⌋₊ + 1)
          ≤ cf1 * (c3 * (n + 1) ^ d + (n + 1) ^ d) :=
            Nat.mul_le_mul_left cf1 (Nat.add_le_add hfloor_c3 h1d)
        _ = cf1 * (c3 + 1) * (n + 1) ^ d := by ring
        _ ≤ cf1 * (c3 + 1) * (n + 1) ^ d * B_exp := Nat.le_mul_of_pos_right _ hB_pos
    have hsub2_le : cf2 * (sub2Budget + 1) ≤ cf2 * 4000000 * (n + 1) ^ d * B_exp := by
      calc cf2 * (sub2Budget + 1)
          ≤ cf2 * (4000000 * (n + 1) ^ 8 * B_exp) := Nat.mul_le_mul_left cf2 hsub2_cost
        _ ≤ cf2 * (4000000 * (n + 1) ^ d * B_exp) :=
            Nat.mul_le_mul_left cf2 (Nat.mul_le_mul_right B_exp (Nat.mul_le_mul_left 4000000 hpow8))
        _ = cf2 * 4000000 * (n + 1) ^ d * B_exp := by ring
    have hfloor_final : c * (n + 1) ^ d * B_exp =
        ⌊polyBound c d n * ((2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ))⌋₊ := by
      have hcast : ((c * (n + 1) ^ d * B_exp : ℕ) : ℝ) =
          polyBound c d n * ((2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ)) := by
        unfold polyBound; dsimp only [B_exp]; push_cast; ring
      rw [← hcast, Nat.floor_natCast]
    rw [← hfloor_final]
    have hpre_le : (t1 + (t2 + t3)) * (8 * logLen (valBound n)) ≤ 100000 * ((n + 1) ^ d * B_exp) := by
      calc (t1 + (t2 + t3)) * (8 * logLen (valBound n))
          ≤ 100000 * (n + 1) ^ 4 := hpre_cost
        _ ≤ 100000 * (n + 1) ^ d := Nat.mul_le_mul_left 100000 hpow4
        _ ≤ 100000 * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_left 100000 (Nat.le_mul_of_pos_right _ hB_pos)
    have hmid_le : (16 * n + 30) * (8 * logLen (valBound n)) ≤ 100000 * ((n + 1) ^ d * B_exp) := by
      calc (16 * n + 30) * (8 * logLen (valBound n))
          ≤ 100000 * (n + 1) ^ 4 := hmid_cost
        _ ≤ 100000 * (n + 1) ^ d := Nat.mul_le_mul_left 100000 hpow4
        _ ≤ 100000 * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_left 100000 (Nat.le_mul_of_pos_right _ hB_pos)
    have hec_le : logLen (extensionCount P) ≤ 40 * ((n + 1) ^ d * B_exp) := by
      calc logLen (extensionCount P)
          ≤ 40 * (n + 1) ^ 2 := hlogEC
        _ ≤ 40 * (n + 1) ^ d := Nat.mul_le_mul_left 40 hpow2
        _ ≤ 40 * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_left 40 (Nat.le_mul_of_pos_right _ hB_pos)
    have hc_exp : c * (n + 1) ^ d * B_exp =
        (1000000000 + cf1 * (c3 + 10) + cf2 * 5000000 +
          logLen base1 + logLen midBase + logLen base2 + logLen endBase) * ((n + 1) ^ d * B_exp) := by
      dsimp only [c]; ring
    have hmul_c1 : cf1 * (c3 + 1) * (n + 1) ^ d * B_exp ≤ cf1 * (c3 + 10) * ((n + 1) ^ d * B_exp) := by
      have : cf1 * (c3 + 1) ≤ cf1 * (c3 + 10) := Nat.mul_le_mul_left cf1 (by omega)
      calc cf1 * (c3 + 1) * (n + 1) ^ d * B_exp
          = (cf1 * (c3 + 1)) * ((n + 1) ^ d * B_exp) := by ring
        _ ≤ (cf1 * (c3 + 10)) * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_right _ this
    have hmul_c2 : cf2 * 4000000 * (n + 1) ^ d * B_exp ≤ cf2 * 5000000 * ((n + 1) ^ d * B_exp) := by
      have : cf2 * 4000000 ≤ cf2 * 5000000 := Nat.mul_le_mul_left cf2 (by omega)
      calc cf2 * 4000000 * (n + 1) ^ d * B_exp
          = (cf2 * 4000000) * ((n + 1) ^ d * B_exp) := by ring
        _ ≤ (cf2 * 5000000) * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_right _ this
    have hmul_l1 : logLen base1 ≤ logLen base1 * ((n + 1) ^ d * B_exp) := Nat.le_mul_of_pos_right _ h1_le_dB
    have hmul_l2 : logLen midBase ≤ logLen midBase * ((n + 1) ^ d * B_exp) := Nat.le_mul_of_pos_right _ h1_le_dB
    have hmul_l3 : logLen base2 ≤ logLen base2 * ((n + 1) ^ d * B_exp) := Nat.le_mul_of_pos_right _ h1_le_dB
    have hmul_l4 : logLen endBase ≤ logLen endBase * ((n + 1) ^ d * B_exp) := Nat.le_mul_of_pos_right _ h1_le_dB
    have hdist : (1000000000 + cf1 * (c3 + 10) + cf2 * 5000000 +
          logLen base1 + logLen midBase + logLen base2 + logLen endBase) * ((n + 1) ^ d * B_exp) =
        1000000000 * ((n + 1) ^ d * B_exp) +
        cf1 * (c3 + 10) * ((n + 1) ^ d * B_exp) +
        cf2 * 5000000 * ((n + 1) ^ d * B_exp) +
        logLen base1 * ((n + 1) ^ d * B_exp) +
        logLen midBase * ((n + 1) ^ d * B_exp) +
        logLen base2 * ((n + 1) ^ d * B_exp) +
        logLen endBase * ((n + 1) ^ d * B_exp) := by ring
    dsimp only [cf1, cf2, base2, base1, endBase, midBase] at *
    omega

end DeadlineDPTimeMain


open CountingLinExt33.Main MinrankTW CountingLinExt33 in
theorem solution :
    CountsInStarTime
      (fun n P => 2 * (n - width P) < n)
      (fun n P => (2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ)) :=
  DeadlineDPTimeMain.deadline_dp_time_proved
