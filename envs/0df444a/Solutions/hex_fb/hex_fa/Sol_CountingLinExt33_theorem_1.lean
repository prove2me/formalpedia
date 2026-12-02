-- Prove2me | solution 1 for CountingLinExt33.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @ogiekako
-- created : 2026-12-01T14:39:33.529368+00:00
-- url     : https://prove2.me/submissions/e55eaeda-2231-4c2e-a1d5-7088456da5c2

import Mathlib
import Definitions.hex_51.hex_46.Def_CountingLinExt33_OddBankDP
import Theorems.hex_15.hex_18.Thm_CountingLinExt33_lemma_3
import Theorems.hex_ef.hex_11.Thm_CountingLinExt33_lemma_6
import Theorems.hex_7e.hex_6a.Thm_CountingLinExt33_neighborhood_split
import Theorems.hex_c5.hex_0a.Thm_CountingLinExt33_state_count
import Theorems.hex_67.hex_fd.Thm_CountingLinExt33_binomial_chain
import Theorems.hex_a9.hex_7b.Thm_CountingLinExt33_countsInStarTime_of_time_only
import Theorems.hex_10.hex_bc.Thm_CountingLinExt33_lemma_7_partition
import Theorems.hex_40.hex_44.Thm_CountingLinExt33_total_state_bound

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Lemma6RAM
open MinrankTW CountingLinExt33 CountingLinExt33.Main
open scoped Classical
lemma encodeGraph_length {n : ℕ} (G : SimpleGraph (Fin n)) :
    (encodeGraph G).length = 2 + n * n := by
  unfold encodeGraph
  simp [List.length_flatMap, List.map_const']
  omega

lemma encodeGraph_getD_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    inputMem (encodeGraph G) 0 = n := by
  unfold inputMem encodeGraph; simp

lemma encodeGraph_getD_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    inputMem (encodeGraph G) 1 = 0 := by
  unfold inputMem encodeGraph; simp

lemma encodeGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    inputMem (encodeGraph G) (2 + u.val * n + v.val) = if G.Adj u v then 1 else 0 := by
  unfold inputMem encodeGraph
  have hlt : u.val * n + v.val < n * n := by
    have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
    rw [Nat.add_mul, one_mul] at h1
    have hv := v.isLt
    omega
  simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD]
  have hidx : 2 + u.val * n + v.val = (u.val * n + v.val) + 2 := by omega
  rw [hidx]
  simp only [List.getElem?_cons_succ]
  -- Index into flatMap of `n` lists each of length `n`
  have hflat : ∀ (l : List (Fin n)) (a : ℕ),
      (l.flatMap (fun i => (List.finRange n).map (fun j => if G.Adj i j then 1 else 0)))[a]? =
        match l[a / n]? with
        | none => none
        | some i =>
          if h : a % n < n then some (if G.Adj i ⟨a % n, h⟩ then 1 else 0) else none := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.flatMap_cons]
      by_cases ha : a < n
      · rw [List.getElem?_append_left (by simp [ha])]
        have hdiv : a / n = 0 := Nat.div_eq_of_lt ha
        have hmod : a % n = a := Nat.mod_eq_of_lt ha
        rw [hdiv, hmod]
        simp [List.getElem?_eq_getElem, ha]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange]
        have hpos : 0 < n := by omega
        have hdiv : a / n = (a - n) / n + 1 := by
          have := Nat.div_add_mod a n
          have := Nat.div_add_mod (a - n) n
          have h1 : a - n + n = a := Nat.sub_add_cancel (by omega)
          have := Nat.add_div_right (a - n) hpos
          rwa [h1] at this
        have hmod : a % n = (a - n) % n := by
          have h1 : a - n + n = a := Nat.sub_add_cancel (by omega)
          have := Nat.add_mod_right (a - n) n
          rwa [h1] at this
        rw [ih (a - n), hdiv, hmod]
        simp
  rw [hflat (List.finRange n) (u.val * n + v.val)]
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hdiv : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.isLt, add_zero]
  have hmod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  rw [hdiv, hmod]
  simp [List.getElem?_eq_getElem, u.isLt, v.isLt]

end Lemma6RAM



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


/-!
# Proof of `CountingLinExt33.theorem_1` (`Solutions/Theorem1Main.lean`)

Combines our proved `CountingLinExt33.lemma_6`, `OddBankDP.twoStageProg`, `OddBankDP.postInnerProg`,
Proved `lemma_7_partition`, Proved `neighborhood_split`, Proved `total_state_bound`, and Proved
`countsInStarTime_of_time_only` to prove `CountingLinExt33.theorem_1`:
`CountsInStarTime (fun _ _ => True) (fun n _ => (33 : ℝ) ^ ((n : ℝ) / 6))`.
-/

namespace Theorem1Main

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP DeadlineDPRAM OrderPrep DualizeAndDP OddBankDP DeadlineDPTimeMain
open scoped Classical

/-! ## Section 1: `progSaveRToQuadOdd` (`baseR n` → `4 * (2 + k) + 151`, plus `151 := n, 155 := 1`) -/

/-- Copies closed order matrix `R` from `baseR n + k` (`64 + k`, `k < n * n`) downwards into
    `4 * (2 + k) + 151 = 4 * k + 159`, and writes `m 151 := n, m 155 := 1`.
    Only writes registers `< 20` and odd addresses `≥ 151`. Leaves `m 6 = n`. -/
def progSaveRToQuadOdd : Stmt :=
  .seqs [
    .const 8 0,
    .const 10 1,
    .add 6 0 8,
    .const 12 0,
    .add 14 6 8,
    .whileNz 8 14 (.seq (.add 12 12 6) (.sub 14 14 10)),
    -- 12 = n * n; set 14 = 64 + n*n, 16 = 159 + 4*n*n
    .const 14 64,
    .add 14 14 12,
    .add 18 12 12,
    .add 16 18 18,
    .const 18 159,
    .add 16 16 18,
    .whileNz 8 12 (.seqs [
      .sub 14 14 10,
      .sub 16 16 10,
      .sub 16 16 10,
      .sub 16 16 10,
      .sub 16 16 10,
      .load 18 14,
      .store 16 18,
      .sub 12 12 10
    ]),
    .const 14 151,
    .store 14 6,
    .const 14 155,
    .store 14 10
  ]

lemma progSaveRToQuadOdd_len : progSaveRToQuadOdd.len = 29 := by decide

lemma encodeOrder_closed_entry {n : ℕ} (R : Fin n → Fin n → Bool) (k : ℕ) (hk : k < n * n) :
    inputMem (encodeOrder ⟨true, R⟩) (2 + k) =
      if R ⟨k / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
           ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero (fun hn0 => by rw [hn0, Nat.mul_zero] at hk; exact Nat.not_lt_zero _ hk))⟩
      then 1 else 0 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (fun hn0 => by rw [hn0, Nat.mul_zero] at hk; exact Nat.not_lt_zero _ hk)
  have hu : k / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hv : k % n < n := Nat.mod_lt k hpos
  have heq : 2 + k = 2 + (⟨k / n, hu⟩ : Fin n).val * n + (⟨k % n, hv⟩ : Fin n).val := by
    have := Nat.div_add_mod k n; dsimp; linarith
  rw [heq, encodeOrder_edge]

set_option maxHeartbeats 2000000 in
theorem hoare_saveRToQuadOdd {P_prog : List Instr} {base n : ℕ} {R : Fin n → Fin n → Bool}
    (hbl : base + 40 ≤ valBound n) :
    Hoare P_prog base (valBound n) progSaveRToQuadOdd
      (fun m => MemB n m ∧ m rN = n ∧
        (∀ u v : Fin n, m (baseR n + u.val * n + v.val) = if R u v then 1 else 0) ∧
        (∀ addr, tmpB n ≤ addr → addr % 2 = 0 → m addr = 0))
      (fun m => MemB n m ∧ m 6 = n ∧
        (∀ k < 2 + n * n, m (4 * k + 151) = inputMem (encodeOrder ⟨true, R⟩) k) ∧
        (∀ addr, tmpB n ≤ addr → addr % 2 = 0 → m addr = 0))
      (12 * n * n + 4 * n + 40) := by
  have h2M := valBound_ge_2M n
  have h10nn := valBound_ge_10nn n
  have hn_vb : n ≤ valBound n := by nlinarith
  have hnn_vb : n * n ≤ valBound n := by nlinarith
  have hrN : rN = 0 := rfl
  intro hc m ⟨hmB, hmN, hR_enc, hEv0⟩
  rw [hrN] at hmN
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 8 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 10 1
  have hm2_0 : m2 0 = n := by dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmN]
  have hm2_8 : m2 8 = 0 := by dsimp only [m2]; rw [Function.update_of_ne (by omega)]; simp [m1]
  have e3 := Exec.add (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm2_0]; omega) (by rw [hm2_8]; omega)
  rw [hm2_0, hm2_8, add_zero] at e3
  let m3 := Function.update m2 6 n
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m4 := Function.update m3 12 0
  have hm4_6 : m4 6 = n := by dsimp only [m4]; rw [Function.update_of_ne (by omega)]; simp [m3]
  have hm4_8 : m4 8 = 0 := by dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_8]
  have hm4_10 : m4 10 = 1 := by dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2]
  have e5 := Exec.add (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm4_6]; omega) (by rw [hm4_8]; omega)
  rw [hm4_6, hm4_8, add_zero] at e5
  let m5 := Function.update m4 14 n
  have hm5B : MemB n m5 := memB_update (memB_update (memB_update (memB_update (memB_update hmB (by omega)) (by omega)) hn_vb) (by omega)) hn_vb
  have hm5_ge20 : ∀ a, 20 ≤ a → m5 a = m a := fun a ha => by
    dsimp only [m5, m4, m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  -- Loop 1: 12 = n * n
  let Inv1 (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ n, MemB n mx ∧ mx 6 = n ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 14 = n - k ∧ mx 12 = k * n ∧
      (∀ a, 20 ≤ a → mx a = m a)
  have hInv1_0 : Inv1 m5 := ⟨0, Nat.zero_le _, hm5B,
    by dsimp only [m5]; rw [Function.update_of_ne (by omega), hm4_6],
    by dsimp only [m5]; rw [Function.update_of_ne (by omega), hm4_8],
    by dsimp only [m5]; rw [Function.update_of_ne (by omega), hm4_10],
    by simp [m5],
    by dsimp only [m5]; rw [Function.update_of_ne (by omega)]; simp [m4],
    hm5_ge20⟩
  have hc_w1 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
  have hw1 := Exec.whileNz_ind (B := valBound n) hc_w1
    (by omega) (by omega) (by simp [Stmt.len]; omega) Inv1 (fun mx => mx 14) 2
    (by
      intro mx ⟨k, hk, hB', h6, h8, h10, h14, h12, hge20⟩ hnz
      have hkn : k < n := by omega
      have hkn1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hkn
      refine ⟨hB' 14, ?_⟩
      have b1 := Exec.add (P := P_prog) (B := valBound n) (m := mx) hc_w1.whileNz_body.seq_left (by omega) (by omega) (by omega) (hB' _) (hB' _)
      rw [h12, h6, show k * n + n = (k + 1) * n by ring] at b1
      let ma := Function.update mx 12 ((k + 1) * n)
      have hmaB : MemB n ma := memB_update hB' (by omega)
      have b2 := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hc_w1.whileNz_body.seq_right (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [show ma 14 = n - k by dsimp only [ma]; rw [Function.update_of_ne (by omega), h14],
          show ma 10 = 1 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]] at b2
      let mb := Function.update ma 14 (n - k - 1)
      refine ⟨mb, 2, le_rfl, b1.seq b2,
        by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
        ⟨k + 1, by omega, memB_update hmaB (by omega),
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h6],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10],
         by simp [mb]; omega,
         by dsimp only [mb]; rw [Function.update_of_ne (by omega)]; simp [ma],
         fun a ha => by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hge20 a ha⟩,
        by simp [mb]; omega⟩)
    n m5 hInv1_0 (by simp [m5])
  rcases hw1 with ⟨m6, s1, hs1, ew1, ⟨k1, hk1, hm6B, hm6_6, hm6_8, hm6_10, _, hm6_12, hm6_ge20⟩, _⟩
  have hk1_eq : k1 = n := by omega
  rw [hk1_eq] at hm6_12
  -- Setup Loop 2: 14 := 64 + n*n, 16 := 159 + 4*n*n
  have hc6 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have e7 := Exec.const (P := P_prog) (B := valBound n) (m := m6) hc6.seq_left (by omega) (by omega)
  let m7 := Function.update m6 14 64
  have hm7B : MemB n m7 := memB_update hm6B (by omega)
  have hm7_12 : m7 12 = n * n := by dsimp only [m7]; rw [Function.update_of_ne (by omega), hm6_12]
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc6.seq_right.seq_left (by omega) (by omega) (by omega) (hm7B _) (hm7B _)
  rw [show m7 14 = 64 by simp [m7], hm7_12] at e8
  let m8 := Function.update m7 14 (64 + n * n)
  have hm8B : MemB n m8 := memB_update hm7B (by nlinarith)
  have hm8_12 : m8 12 = n * n := by dsimp only [m8]; rw [Function.update_of_ne (by omega), hm7_12]
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc6.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm8B _) (hm8B _)
  rw [hm8_12] at e9
  let m9 := Function.update m8 18 (n * n + n * n)
  have hm9B : MemB n m9 := memB_update hm8B (by nlinarith)
  have e10 := Exec.add (P := P_prog) (B := valBound n) (m := m9) hc6.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm9B _) (hm9B _)
  rw [show m9 18 = n * n + n * n by simp [m9]] at e10
  let m10 := Function.update m9 16 (n * n + n * n + (n * n + n * n))
  have hm10B : MemB n m10 := memB_update hm9B (by nlinarith)
  have e11 := Exec.const (P := P_prog) (B := valBound n) (m := m10) hc6.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m11 := Function.update m10 18 159
  have hm11B : MemB n m11 := memB_update hm10B (by omega)
  have hm11_16 : m11 16 = 4 * (n * n) := by dsimp only [m11]; rw [Function.update_of_ne (by omega)]; simp [m10]; ring
  have e12 := Exec.add (P := P_prog) (B := valBound n) (m := m11) hc6.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm11B _) (hm11B _)
  rw [hm11_16, show m11 18 = 159 by simp [m11]] at e12
  let m12 := Function.update m11 16 (4 * (n * n) + 159)
  have hm12B : MemB n m12 := memB_update hm11B (by nlinarith)
  have hm12_ge20 : ∀ a, 20 ≤ a → m12 a = m a := fun a ha => by
    dsimp only [m12, m11, m10, m9, m8, m7]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hm6_ge20 a ha]
  -- Helper: `m (64 + k) = inputMem (encodeOrder ⟨true, R⟩) (2 + k)` for `k < n * n`
  have hm_R_flat : ∀ k < n * n, m (64 + k) = inputMem (encodeOrder ⟨true, R⟩) (2 + k) := fun k hk => by
    have hpos : 0 < n := Nat.pos_of_ne_zero (fun hn0 => by rw [hn0, Nat.mul_zero] at hk; exact Nat.not_lt_zero _ hk)
    have hu : k / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hv : k % n < n := Nat.mod_lt k hpos
    have hidx : 64 + k = baseR n + (⟨k / n, hu⟩ : Fin n).val * n + (⟨k % n, hv⟩ : Fin n).val := by
      unfold baseR; have := Nat.div_add_mod k n; dsimp; linarith
    rw [hidx, hR_enc ⟨k / n, hu⟩ ⟨k % n, hv⟩, encodeOrder_closed_entry R k hk]
  -- Loop 2: copy 64 + k → 4 * k + 159 downwards
  let Inv2 (mx : ℕ → ℕ) : Prop :=
    ∃ rem ≤ n * n, MemB n mx ∧ mx 6 = n ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = rem ∧
      mx 14 = 64 + rem ∧ mx 16 = 4 * rem + 159 ∧
      (∀ k < rem, mx (64 + k) = inputMem (encodeOrder ⟨true, R⟩) (2 + k)) ∧
      (∀ k, rem ≤ k → k < n * n → mx (4 * k + 159) = inputMem (encodeOrder ⟨true, R⟩) (2 + k)) ∧
      (∀ addr, tmpB n ≤ addr → addr % 2 = 0 → mx addr = 0)
  have hInv2_0 : Inv2 m12 := ⟨n * n, le_rfl, hm12B,
    by dsimp only [m12, m11, m10, m9, m8, m7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm6_6],
    by dsimp only [m12, m11, m10, m9, m8, m7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm6_8],
    by dsimp only [m12, m11, m10, m9, m8, m7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm6_10],
    by dsimp only [m12, m11, m10, m9, m8, m7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm6_12],
    by dsimp only [m12, m11, m10, m9]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m8],
    by simp [m12],
    fun k hk => by rw [hm12_ge20 _ (by omega)]; exact hm_R_flat k hk,
    fun _ h1 h2 => by omega,
    fun addr ha hev => by rw [hm12_ge20 addr (by unfold tmpB tmpBase at ha; omega)]; exact hEv0 addr ha hev⟩
  have hc12 := hc6.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have hc_w2 := hc12.seq_left
  have hw2 := Exec.whileNz_ind (B := valBound n) hc_w2
    (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) Inv2 (fun mx => mx 12) 8
    (by
      intro mx ⟨rem, hrem, hB', h6, h8, h10, h12, h14, h16, hSrc, hDst, hEv⟩ hnz
      let k := rem - 1
      have hk_lt : k < n * n := by omega
      have h4k_vb : 4 * rem + 159 ≤ valBound n := by nlinarith
      have h64_vb : 64 + rem ≤ valBound n := by omega
      have hmx_src : mx (64 + k) = inputMem (encodeOrder ⟨true, R⟩) (2 + k) := hSrc k (by omega)
      refine ⟨hB' 12, ?_⟩
      have hb := hc_w2.whileNz_body
      have b1 := Exec.sub (P := P_prog) (B := valBound n) (m := mx) hb.seq_left (by omega) (by omega) (by omega) (hB' _) (hB' _)
      rw [h14, h10, show 64 + rem - 1 = 64 + k by omega] at b1
      let ma := Function.update mx 14 (64 + k)
      have hmaB : MemB n ma := memB_update hB' (by omega)
      have hma_16 : ma 16 = 4 * rem + 159 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h16]
      have hma_10 : ma 10 = 1 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]
      have b2 := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hb.seq_right.seq_left (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [hma_16, hma_10] at b2
      let mb := Function.update ma 16 (4 * rem + 159 - 1)
      have hmbB : MemB n mb := memB_update hmaB (by omega)
      have hmb_10 : mb 10 = 1 := by dsimp only [mb]; rw [Function.update_of_ne (by omega), hma_10]
      have b3 := Exec.sub (P := P_prog) (B := valBound n) (m := mb) hb.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmbB _) (hmbB _)
      rw [show mb 16 = 4 * rem + 159 - 1 by simp [mb], hmb_10] at b3
      let mc := Function.update mb 16 (4 * rem + 159 - 1 - 1)
      have hmcB : MemB n mc := memB_update hmbB (by omega)
      have hmc_10 : mc 10 = 1 := by dsimp only [mc]; rw [Function.update_of_ne (by omega), hmb_10]
      have b4 := Exec.sub (P := P_prog) (B := valBound n) (m := mc) hb.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmcB _) (hmcB _)
      rw [show mc 16 = 4 * rem + 159 - 1 - 1 by simp [mc], hmc_10] at b4
      let md := Function.update mc 16 (4 * rem + 159 - 1 - 1 - 1)
      have hmdB : MemB n md := memB_update hmcB (by omega)
      have hmd_10 : md 10 = 1 := by dsimp only [md]; rw [Function.update_of_ne (by omega), hmc_10]
      have b5 := Exec.sub (P := P_prog) (B := valBound n) (m := md) hb.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmdB _) (hmdB _)
      rw [show md 16 = 4 * rem + 159 - 1 - 1 - 1 by simp [md], hmd_10, show 4 * rem + 159 - 1 - 1 - 1 - 1 = 4 * k + 159 by omega] at b5
      let me := Function.update md 16 (4 * k + 159)
      have hmeB : MemB n me := memB_update hmdB (by omega)
      have hme_14 : me 14 = 64 + k := by
        dsimp only [me, md, mc, mb]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [ma]
      have hme_src : me (64 + k) = inputMem (encodeOrder ⟨true, R⟩) (2 + k) := by
        dsimp only [me, md, mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmx_src]
      have b6 := Exec.load (P := P_prog) (B := valBound n) (m := me) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by rw [hme_14]; omega) (hmeB _)
      rw [hme_14, hme_src] at b6
      let mf := Function.update me 18 (inputMem (encodeOrder ⟨true, R⟩) (2 + k))
      have hmfB : MemB n mf := memB_update hmeB (by rw [← hme_src]; exact hmeB _)
      have hmf_16 : mf 16 = 4 * k + 159 := by dsimp only [mf]; rw [Function.update_of_ne (by omega)]; simp [me]
      have b7 := Exec.store (P := P_prog) (B := valBound n) (m := mf) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by rw [hmf_16]; omega) (hmfB _)
      rw [hmf_16, show mf 18 = inputMem (encodeOrder ⟨true, R⟩) (2 + k) by simp [mf]] at b7
      let mg := Function.update mf (4 * k + 159) (inputMem (encodeOrder ⟨true, R⟩) (2 + k))
      have hmgB : MemB n mg := memB_update hmfB (by rw [← hme_src]; exact hmeB _)
      have hmg_12 : mg 12 = rem := by
        dsimp only [mg, mf, me, md, mc, mb, ma]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), h12]
      have hmg_10 : mg 10 = 1 := by
        dsimp only [mg, mf, me]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmd_10]
      have b8 := Exec.sub (P := P_prog) (B := valBound n) (m := mg) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (hmgB _) (hmgB _)
      rw [hmg_12, hmg_10] at b8
      let mh := Function.update mg 12 (rem - 1)
      have hmh_ag : ∀ a, a ≠ 12 → a ≠ 14 → a ≠ 16 → a ≠ 18 → a ≠ 4 * k + 159 → mh a = mx a := by
        intro a h12a h14a h16a h18a hda
        dsimp only [mh, mg, mf, me, md, mc, mb, ma]
        rw [Function.update_of_ne h12a, Function.update_of_ne hda, Function.update_of_ne h18a,
            Function.update_of_ne h16a, Function.update_of_ne h16a, Function.update_of_ne h16a,
            Function.update_of_ne h16a, Function.update_of_ne h14a]
      refine ⟨mh, 8, le_rfl,
        by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq (b7.seq b8)))))),
        by rw [hmh_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8],
        ⟨k, by omega, memB_update hmgB (by omega),
         by rw [hmh_ag 6 (by omega) (by omega) (by omega) (by omega) (by omega), h6],
         by rw [hmh_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8],
         by rw [hmh_ag 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10],
         by simp [mh, k],
         by dsimp only [mh, mg, mf]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hme_14],
         by dsimp only [mh, mg]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmf_16],
         fun j hj => by rw [hmh_ag (64 + j) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hSrc j (by omega),
         fun j hj1 hj2 => by
          by_cases hjk : j = k
          · subst hjk; dsimp only [mh]; rw [Function.update_of_ne (by omega)]; simp [mg]
          · rw [hmh_ag (4 * j + 159) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hDst j (by omega) hj2,
         fun addr ha hev => by rw [hmh_ag addr (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by omega)]; exact hEv addr ha hev⟩,
        by simp [mh]; omega⟩)
    (n * n) m12 hInv2_0 (by dsimp only [m12, m11, m10, m9, m8, m7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm6_12])
  rcases hw2 with ⟨m13, s2, hs2, ew2, ⟨rem', _, hm13B, hm13_6, _, hm13_10, hm13_12, _, _, _, hm13_Dst, hm13_Ev⟩, hm13_12z⟩
  have hrem0 : rem' = 0 := by omega
  rw [hrem0] at hm13_Dst
  -- Write m 151 := n, m 155 := 1
  have e14 := Exec.const (P := P_prog) (B := valBound n) (m := m13) hc12.seq_right.seq_left (by omega) (by omega)
  let m14 := Function.update m13 14 151
  have hm14B : MemB n m14 := memB_update hm13B (by omega)
  have hm14_6 : m14 6 = n := by dsimp only [m14]; rw [Function.update_of_ne (by omega), hm13_6]
  have e15 := Exec.store (P := P_prog) (B := valBound n) (m := m14) hc12.seq_right.seq_right.seq_left (by omega) (by omega) (by simp [m14]; omega) (hm14B _)
  rw [show m14 14 = 151 by simp [m14], hm14_6] at e15
  let m15 := Function.update m14 151 n
  have hm15B : MemB n m15 := memB_update hm14B hn_vb
  have e16 := Exec.const (P := P_prog) (B := valBound n) (m := m15) hc12.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m16 := Function.update m15 14 155
  have hm16B : MemB n m16 := memB_update hm15B (by omega)
  have hm16_10 : m16 10 = 1 := by dsimp only [m16, m15, m14]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm13_10]
  have e17 := Exec.store (P := P_prog) (B := valBound n) (m := m16) hc12.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by simp [m16]; omega) (hm16B _)
  rw [show m16 14 = 155 by simp [m16], hm16_10] at e17
  let m17 := Function.update m16 155 1
  let totSteps := 1 + (1 + (1 + (1 + (1 + (s1 + (1 + (1 + (1 + (1 + (1 + (1 + (s2 + (1 + (1 + (1 + 1)))))))))))))))
  have htot_le : totSteps ≤ 12 * n * n + 4 * n + 40 := by
    dsimp only [totSteps]; clear * - hs1 hs2; nlinarith
  have e_all : Exec P_prog base progSaveRToQuadOdd.len (valBound n) m m17 totSteps := by
    have e_tail := e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (ew2.seq (e14.seq (e15.seq (e16.seq e17)))))))))
    convert e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (ew1.seq e_tail))))) using 1
    simp [progSaveRToQuadOdd, Stmt.seqs, Stmt.len]
  refine ⟨m17, totSteps, htot_le, e_all, memB_update hm16B (by omega),
    by dsimp only [m17, m16, m15, m14]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm13_6],
    ?_,
    fun addr ha hev => by
      dsimp only [m17, m16, m15, m14]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by unfold tmpB tmpBase at ha; omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by unfold tmpB tmpBase at ha; omega)]
      exact hm13_Ev addr ha hev⟩
  intro k hk
  match k with
  | 0 =>
    dsimp only [m17, m16]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m15, encodeOrder_getD_zero]
  | 1 =>
    simp [m17, encodeOrder_getD_one]
  | j + 2 =>
    have h4 : 4 * (j + 2) + 151 = 4 * j + 159 := by ring
    rw [h4]
    dsimp only [m17, m16, m15, m14]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have h2j : j + 2 = 2 + j := by omega
    rw [h2j]
    exact hm13_Dst j (Nat.zero_le _) (by omega)

/-! ## Section 2: `progZeroEvenBank` (zeroes `2 * r + 20` for all `r : ℕ`) -/

/-- Zeroes even addresses `2 * r + 20` for `r < 2 * n * n + 4 * n + 60`,
    leaving ALL `2 * r + 20` equal to `0` (given `tmpB n ≤ addr → addr % 2 = 0 → m addr = 0`),
    while preserving `m 6 = n` and all odd addresses `≥ 21`. -/
def progZeroEvenBank : Stmt :=
  .seqs [
    .const 8 0,
    .const 10 1,
    .const 12 0,
    .add 14 6 8,
    .whileNz 8 14 (.seq (.add 12 12 6) (.sub 14 14 10)),
    -- 12 = n*n → 12 = 2*n*n + 4*n + 60
    .add 12 12 12,
    .add 14 6 6,
    .add 14 14 14,
    .add 12 12 14,
    .const 14 60,
    .add 12 12 14,
    .const 16 20,
    .whileNz 8 12 (.seqs [
      .store 16 8,
      .add 16 16 10,
      .add 16 16 10,
      .sub 12 12 10
    ])
  ]

lemma progZeroEvenBank_len : progZeroEvenBank.len = 21 := by decide

set_option maxHeartbeats 2000000 in
theorem hoare_zeroEvenBank {P_prog : List Instr} {base n : ℕ} {m0 : ℕ → ℕ}
    (hbl : base + 30 ≤ valBound n) :
    Hoare P_prog base (valBound n) progZeroEvenBank
      (fun m => MemB n m ∧ m 6 = n ∧
        (∀ addr, tmpB n ≤ addr → addr % 2 = 0 → m addr = 0) ∧
        (∀ addr, m addr = m0 addr))
      (fun m => MemB n m ∧ m 6 = n ∧
        (∀ r, m (2 * r + 20) = 0) ∧
        (∀ addr, 21 ≤ addr → addr % 2 = 1 → m addr = m0 addr))
      (16 * n * n + 30 * n + 400) := by
  have h2M := valBound_ge_2M n
  have h10nn := valBound_ge_10nn n
  have hn_vb : n ≤ valBound n := by nlinarith
  have hnn_vb : n * n ≤ valBound n := by nlinarith
  intro hc m ⟨hmB, hm6, hEv0, hm0⟩
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 8 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 10 1
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 12 0
  have hm3_6 : m3 6 = n := by dsimp only [m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm6]
  have hm3_8 : m3 8 = 0 := by dsimp only [m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
  have hm3_10 : m3 10 = 1 := by dsimp only [m3]; rw [Function.update_of_ne (by omega)]; simp [m2]
  have e4 := Exec.add (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm3_6]; omega) (by rw [hm3_8]; omega)
  rw [hm3_6, hm3_8, add_zero] at e4
  let m4 := Function.update m3 14 n
  have hm4B : MemB n m4 := memB_update (memB_update (memB_update (memB_update hmB (by omega)) (by omega)) (by omega)) hn_vb
  have hm4_ge20 : ∀ a, 20 ≤ a → m4 a = m0 a := fun a ha => by
    dsimp only [m4, m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm0 a]
  let Inv1 (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ n, MemB n mx ∧ mx 6 = n ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 14 = n - k ∧ mx 12 = k * n ∧
      (∀ a, 20 ≤ a → mx a = m0 a)
  have hInv1_0 : Inv1 m4 := ⟨0, Nat.zero_le _, hm4B,
    by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_6],
    by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_8],
    by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_10],
    by simp [m4],
    by dsimp only [m4]; rw [Function.update_of_ne (by omega)]; simp [m3],
    hm4_ge20⟩
  have hc_w1 := hc.seq_right.seq_right.seq_right.seq_right.seq_left
  have hw1 := Exec.whileNz_ind (B := valBound n) hc_w1
    (by omega) (by omega) (by simp [Stmt.len]; omega) Inv1 (fun mx => mx 14) 2
    (by
      intro mx ⟨k, hk, hB', h6, h8, h10, h14, h12, hge20⟩ hnz
      have hkn : k < n := by omega
      have hkn1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hkn
      refine ⟨hB' 14, ?_⟩
      have b1 := Exec.add (P := P_prog) (B := valBound n) (m := mx) hc_w1.whileNz_body.seq_left (by omega) (by omega) (by omega) (hB' _) (hB' _)
      rw [h12, h6, show k * n + n = (k + 1) * n by ring] at b1
      let ma := Function.update mx 12 ((k + 1) * n)
      have hmaB : MemB n ma := memB_update hB' (by omega)
      have b2 := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hc_w1.whileNz_body.seq_right (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [show ma 14 = n - k by dsimp only [ma]; rw [Function.update_of_ne (by omega), h14],
          show ma 10 = 1 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]] at b2
      let mb := Function.update ma 14 (n - k - 1)
      refine ⟨mb, 2, le_rfl, b1.seq b2,
        by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
        ⟨k + 1, by omega, memB_update hmaB (by omega),
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h6],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10],
         by simp [mb]; omega,
         by dsimp only [mb]; rw [Function.update_of_ne (by omega)]; simp [ma],
         fun a ha => by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hge20 a ha⟩,
        by simp [mb]; omega⟩)
    n m4 hInv1_0 (by simp [m4])
  rcases hw1 with ⟨m5, s1, hs1, ew1, ⟨k1, hk1, hm5B, hm5_6, hm5_8, hm5_10, _, hm5_12, hm5_ge20⟩, _⟩
  have hk1_eq : k1 = n := by omega
  rw [hk1_eq] at hm5_12
  -- Compute 12 := 2*n*n + 4*n + 60, 16 := 20
  have hc5 := hc.seq_right.seq_right.seq_right.seq_right.seq_right
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc5.seq_left (by omega) (by omega) (by omega) (hm5B _) (hm5B _)
  rw [hm5_12] at e6
  let m6 := Function.update m5 12 (n * n + n * n)
  have hm6B : MemB n m6 := memB_update hm5B (by nlinarith)
  have hm6_6 : m6 6 = n := by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_6]
  have e7 := Exec.add (P := P_prog) (B := valBound n) (m := m6) hc5.seq_right.seq_left (by omega) (by omega) (by omega) (hm6B _) (hm6B _)
  rw [hm6_6] at e7
  let m7 := Function.update m6 14 (n + n)
  have hm7B : MemB n m7 := memB_update hm6B (by omega)
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc5.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm7B _) (hm7B _)
  rw [show m7 14 = n + n by simp [m7]] at e8
  let m8 := Function.update m7 14 (n + n + (n + n))
  have hm8B : MemB n m8 := memB_update hm7B (by omega)
  have hm8_12 : m8 12 = n * n + n * n := by dsimp only [m8, m7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m6]
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc5.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm8B _) (hm8B _)
  rw [hm8_12, show m8 14 = n + n + (n + n) by simp [m8]] at e9
  let m9 := Function.update m8 12 (n * n + n * n + (n + n + (n + n)))
  have hm9B : MemB n m9 := memB_update hm8B (by nlinarith)
  have e10 := Exec.const (P := P_prog) (B := valBound n) (m := m9) hc5.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m10 := Function.update m9 14 60
  have hm10B : MemB n m10 := memB_update hm9B (by omega)
  have hm10_12 : m10 12 = 2 * n * n + 4 * n := by dsimp only [m10]; rw [Function.update_of_ne (by omega)]; simp [m9]; ring
  have e11 := Exec.add (P := P_prog) (B := valBound n) (m := m10) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm10B _) (hm10B _)
  rw [hm10_12, show m10 14 = 60 by simp [m10]] at e11
  let m11 := Function.update m10 12 (2 * n * n + 4 * n + 60)
  have hm11B : MemB n m11 := memB_update hm10B (by nlinarith)
  have e12 := Exec.const (P := P_prog) (B := valBound n) (m := m11) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m12 := Function.update m11 16 20
  have hm12B : MemB n m12 := memB_update hm11B (by omega)
  have hm12_ge20 : ∀ a, 20 ≤ a → m12 a = m0 a := fun a ha => by
    dsimp only [m12, m11, m10, m9, m8, m7, m6]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm5_ge20 a ha]
  let Nlim := 2 * n * n + 4 * n + 60
  let Inv2 (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ Nlim, MemB n mx ∧ mx 6 = n ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = Nlim - k ∧ mx 16 = 2 * k + 20 ∧
      (∀ r < k, mx (2 * r + 20) = 0) ∧
      (∀ addr, tmpB n ≤ addr → addr % 2 = 0 → mx addr = 0) ∧
      (∀ addr, 21 ≤ addr → addr % 2 = 1 → mx addr = m0 addr)
  have hInv2_0 : Inv2 m12 := ⟨0, Nat.zero_le _, hm12B,
    by dsimp only [m12, m11, m10, m9, m8, m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm5_6],
    by dsimp only [m12, m11, m10, m9, m8, m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm5_8],
    by dsimp only [m12, m11, m10, m9, m8, m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm5_10],
    by dsimp only [m12]; rw [Function.update_of_ne (by omega)]; simp [m11, Nlim],
    by simp [m12],
    fun _ hr => by omega,
    fun addr ha hev => by rw [hm12_ge20 addr (by unfold tmpB tmpBase at ha; omega), ← hm0 addr]; exact hEv0 addr ha hev,
    fun addr ha _ => hm12_ge20 addr (by omega)⟩
  have hc_w2 := hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have hw2 := Exec.whileNz_ind (B := valBound n) hc_w2
    (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) Inv2 (fun mx => mx 12) 4
    (by
      intro mx ⟨k, hk, hB', h6, h8, h10, h12, h16, hDone, hHi, hOdd⟩ hnz
      have hk_lt : k < Nlim := by omega
      have h2k_vb : 2 * k + 25 ≤ valBound n := by dsimp only [Nlim] at hk_lt; nlinarith
      refine ⟨hB' 12, ?_⟩
      have hb := hc_w2.whileNz_body
      have b1 := Exec.store (P := P_prog) (B := valBound n) (m := mx) hb.seq_left (by omega) (by omega) (by rw [h16]; omega) (hB' _)
      rw [h16, h8] at b1
      let ma := Function.update mx (2 * k + 20) 0
      have hmaB : MemB n ma := memB_update hB' (by omega)
      have hma_16 : ma 16 = 2 * k + 20 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h16]
      have hma_10 : ma 10 = 1 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]
      have b2 := Exec.add (P := P_prog) (B := valBound n) (m := ma) hb.seq_right.seq_left (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [hma_16, hma_10] at b2
      let mb := Function.update ma 16 (2 * k + 20 + 1)
      have hmbB : MemB n mb := memB_update hmaB (by omega)
      have hmb_10 : mb 10 = 1 := by dsimp only [mb]; rw [Function.update_of_ne (by omega), hma_10]
      have b3 := Exec.add (P := P_prog) (B := valBound n) (m := mb) hb.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmbB _) (hmbB _)
      rw [show mb 16 = 2 * k + 20 + 1 by simp [mb], hmb_10] at b3
      let mc := Function.update mb 16 (2 * k + 20 + 1 + 1)
      have hmcB : MemB n mc := memB_update hmbB (by omega)
      have hmc_12 : mc 12 = Nlim - k := by
        dsimp only [mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h12]
      have hmc_10 : mc 10 = 1 := by dsimp only [mc]; rw [Function.update_of_ne (by omega), hmb_10]
      have b4 := Exec.sub (P := P_prog) (B := valBound n) (m := mc) hb.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (hmcB _) (hmcB _)
      rw [hmc_12, hmc_10] at b4
      let md := Function.update mc 12 (Nlim - k - 1)
      have hmd_ag : ∀ a, a ≠ 12 → a ≠ 16 → a ≠ 2 * k + 20 → md a = mx a := fun a h12a h16a hda => by
        dsimp only [md, mc, mb, ma]
        rw [Function.update_of_ne h12a, Function.update_of_ne h16a, Function.update_of_ne h16a, Function.update_of_ne hda]
      refine ⟨md, 4, le_rfl,
        by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using b1.seq (b2.seq (b3.seq b4)),
        by rw [hmd_ag 8 (by omega) (by omega) (by omega), h8],
        ⟨k + 1, by omega, memB_update hmcB (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (by dsimp only [Nlim]; nlinarith))),
         by rw [hmd_ag 6 (by omega) (by omega) (by omega), h6],
         by rw [hmd_ag 8 (by omega) (by omega) (by omega), h8],
         by rw [hmd_ag 10 (by omega) (by omega) (by omega), h10],
         by simp [md]; omega,
         by dsimp only [md]; rw [Function.update_of_ne (by omega)]; simp [mc]; omega,
         fun r hr => by
          by_cases hrk : r = k
          · subst hrk; dsimp only [md, mc, mb]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [ma]
          · rw [hmd_ag (2 * r + 20) (by omega) (by omega) (by omega)]; exact hDone r (by omega),
         fun addr ha hev => by
          by_cases hda : addr = 2 * k + 20
          · subst hda; dsimp only [md, mc, mb]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [ma]
          · rw [hmd_ag addr (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) hda]; exact hHi addr ha hev,
         fun addr ha hodd => by rw [hmd_ag addr (by omega) (by omega) (by omega)]; exact hOdd addr ha hodd⟩,
        by simp [md]; omega⟩)
    Nlim m12 hInv2_0 (by dsimp only [m12]; rw [Function.update_of_ne (by omega)]; simp [m11, Nlim])
  rcases hw2 with ⟨m13, s2, hs2, ew2, ⟨k2, hk2, hm13B, hm13_6, _, _, hm13_12, _, hm13_Done, hm13_Hi, hm13_Odd⟩, hm13_12z⟩
  have hk2_eq : k2 = Nlim := by omega
  rw [hk2_eq] at hm13_Done
  let totSteps := 1 + (1 + (1 + (1 + (s1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + s2)))))))))))
  have htot_le : totSteps ≤ 16 * n * n + 30 * n + 400 := by
    dsimp only [totSteps, Nlim] at *; clear * - hs1 hs2; nlinarith
  have e_all : Exec P_prog base progZeroEvenBank.len (valBound n) m m13 totSteps := by
    have e_tail := e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq ew2))))))
    convert e1.seq (e2.seq (e3.seq (e4.seq (ew1.seq e_tail)))) using 1
    simp [progZeroEvenBank, Stmt.seqs, Stmt.len]
  refine ⟨m13, totSteps, htot_le, e_all, hm13B, hm13_6, ?_, hm13_Odd⟩
  intro r
  by_cases hr : r < Nlim
  · exact hm13_Done r hr
  · exact hm13_Hi (2 * r + 20) (by unfold tmpB tmpBase; dsimp only [Nlim] at hr; nlinarith) (by omega)

/-! ## Section 3: `progWriteCompEvenBank` (writes `encodeGraph (comparability P)` to even bank `2 * r + 20`) -/

def writeCompInnerLoop : Stmt :=
  .whileNz 1 9 (.seqs [
    .load 13 10,
    .load 14 11,
    .add 13 13 14,
    .store 12 13,
    .add 10 10 15,
    .add 11 11 3,
    .add 12 12 16,
    .sub 9 9 2
  ])

/-- Reads closed order `R` from `4 * (2 + u*n + v) + 151` and writes `encodeGraph (comparability P)`
    into even bank `2 * r + 20` (assuming even bank is initially all 0 and `m 6 = n`),
    then sets `m 0 = 0, m 2 = 20`. Uses ONLY registers `0..16`, preserving all odd addresses `≥ 21`. -/
def progWriteCompEvenBank : Stmt :=
  .seqs [
    .const 1 0,
    .const 2 1,
    .add 0 6 1,       -- 0 = n
    .const 15 4,
    .const 16 2,
    .add 4 0 0,       -- 4 = 2*n
    .add 3 4 4,       -- 3 = 4*n
    .const 12 20,
    .store 12 0,      -- m 20 := n
    .add 5 0 1,       -- 5 = remU = n
    .const 6 159,     -- 6 = row4 = 4*0*n + 159
    .const 7 159,     -- 7 = col4 = 4*0 + 159
    .const 8 24,      -- 8 = outRow = 2*(2 + 0*n) + 20
    .whileNz 1 5 (.seqs [
      .add 9 0 1,     -- 9 = remV = n
      .add 10 6 1,    -- 10 = pUV = row4
      .add 11 7 1,    -- 11 = pVU = col4
      .add 12 8 1,    -- 12 = pOut = outRow
      writeCompInnerLoop,
      .add 6 6 3,
      .add 7 7 15,
      .add 8 8 4,
      .sub 5 5 2
    ]),
    .const 0 0,
    .const 2 20
  ]

lemma progWriteCompEvenBank_len : progWriteCompEvenBank.len = 35 := by decide

set_option maxHeartbeats 2000000 in
private lemma hoare_writeCompInner {P_prog : List Instr} {base n u : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {m0 : ℕ → ℕ}
    (hun : u < n)
    (hR : ∀ a b, R a b = true ↔ P.lt a b)
    (hR_quad : ∀ a b : Fin n, m0 (4 * (2 + a.val * n + b.val) + 151) = if R a b then 1 else 0)
    (hbl : base + 12 ≤ valBound n) :
    Hoare P_prog base (valBound n) writeCompInnerLoop
      (fun m => MemB n m ∧ m 0 = n ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 4 * n ∧ m 4 = 2 * n ∧
        m 15 = 4 ∧ m 16 = 2 ∧ m 5 = n - u ∧ m 6 = 4 * u * n + 159 ∧ m 7 = 4 * u + 159 ∧
        m 8 = 2 * u * n + 24 ∧ m 9 = n ∧
        m 10 = 4 * u * n + 159 ∧ m 11 = 4 * u + 159 ∧ m 12 = 2 * u * n + 24 ∧
        m 20 = n ∧ m 22 = 0 ∧
        (∀ i j : Fin n, i.val < u → m (2 * (2 + i.val * n + j.val) + 20) = if (comparability P).Adj i j then 1 else 0) ∧
        (∀ r, 2 + n * n ≤ r → m (2 * r + 20) = 0) ∧
        (∀ addr, 21 ≤ addr → addr % 2 = 1 → m addr = m0 addr))
      (fun m => MemB n m ∧ m 0 = n ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 4 * n ∧ m 4 = 2 * n ∧
        m 15 = 4 ∧ m 16 = 2 ∧ m 5 = n - u ∧ m 6 = 4 * u * n + 159 ∧ m 7 = 4 * u + 159 ∧
        m 8 = 2 * u * n + 24 ∧ m 20 = n ∧ m 22 = 0 ∧
        (∀ i j : Fin n, i.val < u → m (2 * (2 + i.val * n + j.val) + 20) = if (comparability P).Adj i j then 1 else 0) ∧
        (∀ j : Fin n, m (2 * (2 + u * n + j.val) + 20) = if (comparability P).Adj ⟨u, hun⟩ j then 1 else 0) ∧
        (∀ r, 2 + n * n ≤ r → m (2 * r + 20) = 0) ∧
        (∀ addr, 21 ≤ addr → addr % 2 = 1 → m addr = m0 addr))
      (10 * n + 1) := by
  have h10nn := valBound_ge_10nn n
  let uf : Fin n := ⟨u, hun⟩
  have hadj_sum : ∀ a b : Fin n,
      (if R a b then 1 else 0) + (if R b a then 1 else 0) = if (comparability P).Adj a b then 1 else 0 := by
    intro a b
    unfold comparability
    dsimp only
    by_cases hab : P.lt a b
    · have hba : ¬ P.lt b a := @lt_asymm _ P.toPreorder _ _ hab
      rw [if_pos ((hR a b).mpr hab), if_neg (fun h => hba ((hR b a).mp h)), if_pos (Or.inl hab)]
    · by_cases hba : P.lt b a
      · rw [if_neg (fun h => hab ((hR a b).mp h)), if_pos ((hR b a).mpr hba), if_pos (Or.inr hba)]
      · rw [if_neg (fun h => hab ((hR a b).mp h)), if_neg (fun h => hba ((hR b a).mp h)), if_neg (by tauto)]
  intro hc_wv md ⟨hmdB, h0, h1, h2, h3, h4, h15, h16, h5, h6, h7, h8, h9, h10, h11, h12, h20, h22, hDoneU, hEvHi, hOdd⟩
  let InvV (my : ℕ → ℕ) : Prop :=
    ∃ v ≤ n, MemB n my ∧ my 0 = n ∧ my 1 = 0 ∧ my 2 = 1 ∧ my 3 = 4 * n ∧ my 4 = 2 * n ∧
      my 15 = 4 ∧ my 16 = 2 ∧ my 5 = n - u ∧ my 6 = 4 * u * n + 159 ∧ my 7 = 4 * u + 159 ∧
      my 8 = 2 * u * n + 24 ∧ my 9 = n - v ∧
      my 10 = 4 * (u * n + v) + 159 ∧ my 11 = 4 * (v * n + u) + 159 ∧
      my 12 = 2 * (u * n + v) + 24 ∧ my 20 = n ∧ my 22 = 0 ∧
      (∀ i j : Fin n, i.val < u → my (2 * (2 + i.val * n + j.val) + 20) = if (comparability P).Adj i j then 1 else 0) ∧
      (∀ j : Fin n, j.val < v → my (2 * (2 + u * n + j.val) + 20) = if (comparability P).Adj uf j then 1 else 0) ∧
      (∀ r, 2 + n * n ≤ r → my (2 * r + 20) = 0) ∧
      (∀ addr, 21 ≤ addr → addr % 2 = 1 → my addr = m0 addr)
  have hInvV_0 : InvV md := ⟨0, Nat.zero_le _, hmdB, h0, h1, h2, h3, h4, h15, h16, h5, h6, h7, h8,
    by simpa using h9, by rw [h10]; ring, by simpa using h11, by rw [h12]; ring,
    h20, h22, hDoneU, fun _ hj => by omega, hEvHi, hOdd⟩
  have hwv := Exec.whileNz_ind (B := valBound n) hc_wv
    (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) InvV (fun my => my 9) 8
    (by
      intro my ⟨v, hv, hyB, hy0, hy1, hy2, hy3, hy4, hy15, hy16, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12, hy20, hy22, hyDoneU, hyDoneV, hyEvHi, hyOdd⟩ hvnz
      have hvn : v < n := by omega
      let vf : Fin n := ⟨v, hvn⟩
      have huv_lt : u * n + v < n * n := by
        have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hun
        have : (u + 1) * n = u * n + n := by ring
        omega
      have hvu_lt : v * n + u < n * n := by
        have : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hvn
        have : (v + 1) * n = v * n + n := by ring
        omega
      have h4uv_vb : 4 * (u * n + v) + 170 ≤ valBound n := by clear * - huv_lt h10nn; nlinarith
      have h4vu_vb : 4 * (v * n + u) + 4 * n + 170 ≤ valBound n := by clear * - hvu_lt h10nn; nlinarith
      have hpuv_eq : 4 * (u * n + v) + 159 = 4 * (2 + uf.val * n + vf.val) + 151 := by dsimp [uf, vf]; ring
      have hpvu_eq : 4 * (v * n + u) + 159 = 4 * (2 + vf.val * n + uf.val) + 151 := by dsimp [uf, vf]; ring
      have hmy_uv : my (4 * (u * n + v) + 159) = if R uf vf then 1 else 0 := by
        rw [hyOdd _ (by omega) (by omega), hpuv_eq]; exact hR_quad uf vf
      have hmy_vu : my (4 * (v * n + u) + 159) = if R vf uf then 1 else 0 := by
        rw [hyOdd _ (by omega) (by omega), hpvu_eq]; exact hR_quad vf uf
      refine ⟨hyB 9, ?_⟩
      have hbv := hc_wv.whileNz_body
      have v1 := Exec.load (P := P_prog) (B := valBound n) (m := my) hbv.seq_left (by omega) (by omega) (by rw [hy10]; omega) (hyB _)
      rw [hy10, hmy_uv] at v1
      let y1 := Function.update my 13 (if R uf vf then 1 else 0)
      have hy1B : MemB n y1 := memB_update hyB (by split_ifs <;> omega)
      have hy1_11 : y1 11 = 4 * (v * n + u) + 159 := by dsimp only [y1]; rw [Function.update_of_ne (by omega), hy11]
      have hy1_vu : y1 (4 * (v * n + u) + 159) = if R vf uf then 1 else 0 := by dsimp only [y1]; rw [Function.update_of_ne (by omega), hmy_vu]
      have v2 := Exec.load (P := P_prog) (B := valBound n) (m := y1) hbv.seq_right.seq_left (by omega) (by omega) (by rw [hy1_11]; omega) (hy1B _)
      rw [hy1_11, hy1_vu] at v2
      let y2 := Function.update y1 14 (if R vf uf then 1 else 0)
      have hy2B : MemB n y2 := memB_update hy1B (by split_ifs <;> omega)
      have v3 := Exec.add (P := P_prog) (B := valBound n) (m := y2) hbv.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hy2B _) (hy2B _)
      rw [show y2 13 = if R uf vf then 1 else 0 by dsimp only [y2]; rw [Function.update_of_ne (by omega)]; simp [y1],
          show y2 14 = if R vf uf then 1 else 0 by simp [y2], hadj_sum uf vf] at v3
      let y3 := Function.update y2 13 (if (comparability P).Adj uf vf then 1 else 0)
      have hy3B : MemB n y3 := memB_update hy2B (by split_ifs <;> omega)
      have hy3_12 : y3 12 = 2 * (u * n + v) + 24 := by dsimp only [y3, y2, y1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hy12]
      have v4 := Exec.store (P := P_prog) (B := valBound n) (m := y3) hbv.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by rw [hy3_12]; omega) (hy3B _)
      rw [hy3_12, show y3 13 = if (comparability P).Adj uf vf then 1 else 0 by simp [y3]] at v4
      let y4 := Function.update y3 (2 * (u * n + v) + 24) (if (comparability P).Adj uf vf then 1 else 0)
      have hy4B : MemB n y4 := memB_update hy3B (by split_ifs <;> omega)
      have hy4_fr : ∀ a, a ≠ 13 → a ≠ 14 → a ≠ 2 * (u * n + v) + 24 → y4 a = my a := fun a h13 h14 hda => by
        dsimp only [y4, y3, y2, y1]; rw [Function.update_of_ne hda, Function.update_of_ne h13, Function.update_of_ne h14, Function.update_of_ne h13]
      have v5 := Exec.add (P := P_prog) (B := valBound n) (m := y4) hbv.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hy4B _) (hy4B _)
      rw [(hy4_fr 10 (by omega) (by omega) (by omega)).trans hy10, (hy4_fr 15 (by omega) (by omega) (by omega)).trans hy15] at v5
      let y5 := Function.update y4 10 (4 * (u * n + v) + 159 + 4)
      have hy5B : MemB n y5 := memB_update hy4B (by omega)
      have v6 := Exec.add (P := P_prog) (B := valBound n) (m := y5) hbv.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hy5B _) (hy5B _)
      rw [show y5 11 = 4 * (v * n + u) + 159 by dsimp only [y5]; rw [Function.update_of_ne (by omega), hy4_fr 11 (by omega) (by omega) (by omega), hy11],
          show y5 3 = 4 * n by dsimp only [y5]; rw [Function.update_of_ne (by omega), hy4_fr 3 (by omega) (by omega) (by omega), hy3]] at v6
      let y6 := Function.update y5 11 (4 * (v * n + u) + 159 + 4 * n)
      have hy6B : MemB n y6 := memB_update hy5B (by omega)
      have v7 := Exec.add (P := P_prog) (B := valBound n) (m := y6) hbv.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hy6B _) (hy6B _)
      rw [show y6 12 = 2 * (u * n + v) + 24 by dsimp only [y6, y5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hy4_fr 12 (by omega) (by omega) (by omega), hy12],
          show y6 16 = 2 by dsimp only [y6, y5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hy4_fr 16 (by omega) (by omega) (by omega), hy16]] at v7
      let y7 := Function.update y6 12 (2 * (u * n + v) + 24 + 2)
      have hy7B : MemB n y7 := memB_update hy6B (by omega)
      have v8 := Exec.sub (P := P_prog) (B := valBound n) (m := y7) hbv.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (hy7B _) (hy7B _)
      rw [show y7 9 = n - v by dsimp only [y7, y6, y5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hy4_fr 9 (by omega) (by omega) (by omega), hy9],
          show y7 2 = 1 by dsimp only [y7, y6, y5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hy4_fr 2 (by omega) (by omega) (by omega), hy2]] at v8
      let y8 := Function.update y7 9 (n - v - 1)
      have hy8_ag : ∀ a, a ≠ 9 → a ≠ 10 → a ≠ 11 → a ≠ 12 → a ≠ 13 → a ≠ 14 → a ≠ 2 * (u * n + v) + 24 → y8 a = my a := by
        intro a h9a h10a h11a h12a h13a h14a hda
        dsimp only [y8, y7, y6, y5]
        rw [Function.update_of_ne h9a, Function.update_of_ne h12a, Function.update_of_ne h11a, Function.update_of_ne h10a,
            hy4_fr a h13a h14a hda]
      refine ⟨y8, 8, le_rfl,
        by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using v1.seq (v2.seq (v3.seq (v4.seq (v5.seq (v6.seq (v7.seq v8)))))),
        by rw [hy8_ag 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy1],
        ⟨v + 1, by omega, memB_update hy7B (by omega),
         by rw [hy8_ag 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy0],
         by rw [hy8_ag 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy1],
         by rw [hy8_ag 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy2],
         by rw [hy8_ag 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy3],
         by rw [hy8_ag 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy4],
         by rw [hy8_ag 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy15],
         by rw [hy8_ag 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy16],
         by rw [hy8_ag 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy5],
         by rw [hy8_ag 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy6],
         by rw [hy8_ag 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy7],
         by rw [hy8_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy8],
         by simp [y8]; omega,
         by dsimp only [y8, y7, y6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [y5]; ring,
         by dsimp only [y8, y7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [y6]; ring,
         by dsimp only [y8]; rw [Function.update_of_ne (by omega)]; simp [y7]; ring,
         by rw [hy8_ag 20 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy20],
         by rw [hy8_ag 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hy22],
         fun i j hi => by
          have hne_out : 2 * (2 + i.val * n + j.val) + 20 ≠ 2 * (u * n + v) + 24 := by
            have h1 : (i.val + 1) * n ≤ u * n := Nat.mul_le_mul_right n hi
            have h2 : (i.val + 1) * n = i.val * n + n := by ring
            have := j.isLt; omega
          rw [hy8_ag _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hne_out]
          exact hyDoneU i j hi,
         fun j hj => by
          by_cases hjv : j.val = v
          · have hjeq : j = vf := Fin.ext hjv
            subst hjeq
            have haddr_eq : 2 * (2 + u * n + vf.val) + 20 = 2 * (u * n + v) + 24 := by dsimp [vf]; ring
            rw [haddr_eq]
            dsimp only [y8, y7, y6, y5]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            simp [y4]
          · rw [hy8_ag _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hyDoneV j (by omega),
         fun r hr => by rw [hy8_ag _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hyEvHi r hr,
         fun addr ha hodd => by rw [hy8_ag addr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hyOdd addr ha hodd⟩,
        by simp [y8]; omega⟩)
    n md hInvV_0 (le_of_eq h9)
  rcases hwv with ⟨me, sv, hsv, ewv, ⟨kv, hkv, hmeB, hme0, hme1, hme2, hme3, hme4, hme15, hme16, hme5, hme6, hme7, hme8, hme9, _, _, _, hme20, hme22, hmeDoneU, hmeDoneV, hmeEvHi, hmeOdd⟩, hme9z⟩
  have hkv_eq : kv = n := by clear * - hkv hme9 hme9z; omega
  rw [hkv_eq] at hmeDoneV
  exact ⟨me, sv, by omega, ewv, hmeB, hme0, hme1, hme2, hme3, hme4, hme15, hme16, hme5, hme6, hme7, hme8, hme20, hme22, hmeDoneU, fun j => hmeDoneV j j.isLt, hmeEvHi, hmeOdd⟩

set_option maxHeartbeats 2000000 in
theorem hoare_writeCompEvenBank {P_prog : List Instr} {base n : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {m0 : ℕ → ℕ}
    (hR : ∀ u v, R u v = true ↔ P.lt u v)
    (hbl : base + 45 ≤ valBound n) :
    Hoare P_prog base (valBound n) progWriteCompEvenBank
      (fun m => MemB n m ∧ m 6 = n ∧
        (∀ r, m (2 * r + 20) = 0) ∧
        (∀ u v : Fin n, m (4 * (2 + u.val * n + v.val) + 151) = if R u v then 1 else 0) ∧
        (∀ addr, m addr = m0 addr))
      (fun m => MemB n m ∧
        RAMReloc.BankMatchOff 20 (inputMem (encodeGraph (comparability P))) m ∧
        (∀ addr, 21 ≤ addr → addr % 2 = 1 → m addr = m0 addr))
      (12 * n * n + 10 * n + 30) := by
  have h2M := valBound_ge_2M n
  have h10nn := valBound_ge_10nn n
  have hn_vb : n ≤ valBound n := by nlinarith
  have hnn_vb : n * n ≤ valBound n := by nlinarith
  intro hc m ⟨hmB, hm6, hEv0, hR_quad, hm0⟩
  have hR_m0 : ∀ a b : Fin n, m0 (4 * (2 + a.val * n + b.val) + 151) = if R a b then 1 else 0 :=
    fun a b => (hm0 _).symm.trans (hR_quad a b)
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 1 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 2 1
  have hm2_6 : m2 6 = n := by dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm6]
  have hm2_1 : m2 1 = 0 := by dsimp only [m2]; rw [Function.update_of_ne (by omega)]; simp [m1]
  have e3 := Exec.add (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm2_6]; omega) (by rw [hm2_1]; omega)
  rw [hm2_6, hm2_1, add_zero] at e3
  let m3 := Function.update m2 0 n
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m4 := Function.update m3 15 4
  have e5 := Exec.const (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m5 := Function.update m4 16 2
  have hm5_0 : m5 0 = n := by dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m3]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm5_0]; omega) (by rw [hm5_0]; omega)
  rw [hm5_0, show n + n = 2 * n by ring] at e6
  let m6 := Function.update m5 4 (2 * n)
  have e7 := Exec.add (P := P_prog) (B := valBound n) (m := m6) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m6]; omega) (by simp [m6]; omega)
  rw [show m6 4 = 2 * n by simp [m6], show 2 * n + 2 * n = 4 * n by ring] at e7
  let m7 := Function.update m6 3 (4 * n)
  have e8 := Exec.const (P := P_prog) (B := valBound n) (m := m7) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m8 := Function.update m7 12 20
  have hm8_0 : m8 0 = n := by dsimp only [m8, m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm5_0]
  have e9 := Exec.store (P := P_prog) (B := valBound n) (m := m8) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by simp [m8]; omega) (by rw [hm8_0]; omega)
  rw [show m8 12 = 20 by simp [m8], hm8_0] at e9
  let m9 := Function.update m8 20 n
  have hm9_0 : m9 0 = n := by dsimp only [m9]; rw [Function.update_of_ne (by omega), hm8_0]
  have hm9_1 : m9 1 = 0 := by
    dsimp only [m9, m8, m7, m6, m5, m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_1]
  have hc9 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have e10 := Exec.add (P := P_prog) (B := valBound n) (m := m9) hc9.seq_left (by omega) (by omega) (by omega) (by rw [hm9_0]; omega) (by rw [hm9_1]; omega)
  rw [hm9_0, hm9_1, add_zero] at e10
  let m10 := Function.update m9 5 n
  have e11 := Exec.const (P := P_prog) (B := valBound n) (m := m10) hc9.seq_right.seq_left (by omega) (by omega)
  let m11 := Function.update m10 6 159
  have e12 := Exec.const (P := P_prog) (B := valBound n) (m := m11) hc9.seq_right.seq_right.seq_left (by omega) (by omega)
  let m12 := Function.update m11 7 159
  have e13 := Exec.const (P := P_prog) (B := valBound n) (m := m12) hc9.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m13 := Function.update m12 8 24
  have hm13B : MemB n m13 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hmB
    (by omega)) (by omega)) hn_vb) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) hn_vb) hn_vb) (by omega)) (by omega)) (by omega)
  have hm13_gt20 : ∀ a, 21 ≤ a → m13 a = m a := fun a ha => by
    dsimp only [m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
  -- Outer loop invariant
  let InvU (mx : ℕ → ℕ) : Prop :=
    ∃ u ≤ n, MemB n mx ∧ mx 0 = n ∧ mx 1 = 0 ∧ mx 2 = 1 ∧ mx 3 = 4 * n ∧ mx 4 = 2 * n ∧
      mx 15 = 4 ∧ mx 16 = 2 ∧ mx 5 = n - u ∧ mx 6 = 4 * u * n + 159 ∧ mx 7 = 4 * u + 159 ∧
      mx 8 = 2 * u * n + 24 ∧ mx 20 = n ∧ mx 22 = 0 ∧
      (∀ i j : Fin n, i.val < u → mx (2 * (2 + i.val * n + j.val) + 20) = if (comparability P).Adj i j then 1 else 0) ∧
      (∀ r, 2 + n * n ≤ r → mx (2 * r + 20) = 0) ∧
      (∀ addr, 21 ≤ addr → addr % 2 = 1 → mx addr = m0 addr)
  have hInvU_0 : InvU m13 := ⟨0, Nat.zero_le _, hm13B,
    by dsimp only [m13, m12, m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm9_0],
    by dsimp only [m13, m12, m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm9_1],
    by dsimp only [m13, m12, m11, m10, m9, m8, m7, m6, m5, m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2],
    by dsimp only [m13, m12, m11, m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m7],
    by dsimp only [m13, m12, m11, m10, m9, m8, m7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m6],
    by dsimp only [m13, m12, m11, m10, m9, m8, m7, m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m4],
    by dsimp only [m13, m12, m11, m10, m9, m8, m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m5],
    by dsimp only [m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m10],
    by dsimp only [m13, m12]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m11],
    by dsimp only [m13]; rw [Function.update_of_ne (by omega)]; simp [m12],
    by simp [m13],
    by dsimp only [m13, m12, m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m9],
    by rw [hm13_gt20 22 (by omega)]; exact hEv0 1,
    fun _ _ hi => by omega,
    fun r hr => by rw [hm13_gt20 _ (by omega)]; exact hEv0 r,
    fun addr ha _ => by rw [hm13_gt20 addr ha, hm0 addr]⟩
  have hc13 := hc9.seq_right.seq_right.seq_right.seq_right
  have hc_wu := hc13.seq_left
  have hwu := Exec.whileNz_ind (B := valBound n) hc_wu
    (by omega) (by omega) (by simp [writeCompInnerLoop, Stmt.seqs, Stmt.len]; omega) InvU (fun mx => mx 5) (10 * n + 9)
    (by
      intro mx ⟨u, hu, hB', h0, h1, h2, h3, h4, h15, h16, h5, h6, h7, h8, h20, h22, hDoneU, hEvHi, hOdd⟩ hnz
      have hun : u < n := by omega
      let uf : Fin n := ⟨u, hun⟩
      have hu_n_vb : 4 * (u + 1) * n + 165 ≤ valBound n := by
        have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hun
        clear * - this h10nn; nlinarith
      have h4un_vb : 4 * u * n + 159 ≤ valBound n := by
        have : 4 * u * n ≤ 4 * (u + 1) * n := by clear * -; nlinarith
        omega
      have h2un_vb : 2 * u * n + 24 ≤ valBound n := by
        have : 2 * u * n ≤ 4 * (u + 1) * n := by clear * -; nlinarith
        omega
      refine ⟨hB' 5, ?_⟩
      have hbu := hc_wu.whileNz_body
      -- Setup inner loop: 9 := n, 10 := row4, 11 := col4, 12 := outRow
      have u1 := Exec.add (P := P_prog) (B := valBound n) (m := mx) hbu.seq_left (by omega) (by omega) (by omega) (hB' _) (hB' _)
      rw [h0, h1, add_zero] at u1
      let ma := Function.update mx 9 n
      have hmaB : MemB n ma := memB_update hB' hn_vb
      have u2 := Exec.add (P := P_prog) (B := valBound n) (m := ma) hbu.seq_right.seq_left (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [show ma 6 = 4 * u * n + 159 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h6],
          show ma 1 = 0 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h1], add_zero] at u2
      let mb := Function.update ma 10 (4 * u * n + 159)
      have hmbB : MemB n mb := memB_update hmaB (by omega)
      have u3 := Exec.add (P := P_prog) (B := valBound n) (m := mb) hbu.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmbB _) (hmbB _)
      rw [show mb 7 = 4 * u + 159 by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h7],
          show mb 1 = 0 by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h1], add_zero] at u3
      let mc := Function.update mb 11 (4 * u + 159)
      have hmcB : MemB n mc := memB_update hmbB (by omega)
      have u4 := Exec.add (P := P_prog) (B := valBound n) (m := mc) hbu.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmcB _) (hmcB _)
      rw [show mc 8 = 2 * u * n + 24 by dsimp only [mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
          show mc 1 = 0 by dsimp only [mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h1], add_zero] at u4
      let md := Function.update mc 12 (2 * u * n + 24)
      have hmdB : MemB n md := memB_update hmcB (by omega)
      have hmd_fr : ∀ a, a ≠ 9 → a ≠ 10 → a ≠ 11 → a ≠ 12 → md a = mx a := fun a h9 h10 h11 h12 => by
        dsimp only [md, mc, mb, ma]
        rw [Function.update_of_ne h12, Function.update_of_ne h11, Function.update_of_ne h10, Function.update_of_ne h9]
      have hc_wv := hbu.seq_right.seq_right.seq_right.seq_right.seq_left
      have hwv := hoare_writeCompInner hun hR hR_m0 (by simp [Stmt.len]; omega) hc_wv md
        ⟨hmdB,
         (hmd_fr 0 (by omega) (by omega) (by omega) (by omega)).trans h0,
         (hmd_fr 1 (by omega) (by omega) (by omega) (by omega)).trans h1,
         (hmd_fr 2 (by omega) (by omega) (by omega) (by omega)).trans h2,
         (hmd_fr 3 (by omega) (by omega) (by omega) (by omega)).trans h3,
         (hmd_fr 4 (by omega) (by omega) (by omega) (by omega)).trans h4,
         (hmd_fr 15 (by omega) (by omega) (by omega) (by omega)).trans h15,
         (hmd_fr 16 (by omega) (by omega) (by omega) (by omega)).trans h16,
         (hmd_fr 5 (by omega) (by omega) (by omega) (by omega)).trans h5,
         (hmd_fr 6 (by omega) (by omega) (by omega) (by omega)).trans h6,
         (hmd_fr 7 (by omega) (by omega) (by omega) (by omega)).trans h7,
         (hmd_fr 8 (by omega) (by omega) (by omega) (by omega)).trans h8,
         by dsimp only [md, mc, mb]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [ma],
         by dsimp only [md, mc]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [mb],
         by dsimp only [md]; rw [Function.update_of_ne (by omega)]; simp [mc],
         by simp [md],
         (hmd_fr 20 (by omega) (by omega) (by omega) (by omega)).trans h20,
         (hmd_fr 22 (by omega) (by omega) (by omega) (by omega)).trans h22,
         fun i j hi => by rw [hmd_fr _ (by omega) (by omega) (by omega) (by omega)]; exact hDoneU i j hi,
         fun r hr => by rw [hmd_fr _ (by omega) (by omega) (by omega) (by omega)]; exact hEvHi r hr,
         fun addr ha hodd => by rw [hmd_fr addr (by omega) (by omega) (by omega) (by omega)]; exact hOdd addr ha hodd⟩
      rcases hwv with ⟨me, sv, hsv, ewv, hmeB, hme0, hme1, hme2, hme3, hme4, hme15, hme16, hme5, hme6, hme7, hme8, hme20, hme22, hmeDoneU, hmeDoneV, hmeEvHi, hmeOdd⟩
      -- Update outer loop pointers: 6 += 3, 7 += 15, 8 += 4, 5 -= 2
      have hc_after := hbu.seq_right.seq_right.seq_right.seq_right.seq_right
      have u5 := Exec.add (P := P_prog) (B := valBound n) (m := me) hc_after.seq_left (by omega) (by omega) (by omega) (hmeB _) (hmeB _)
      rw [hme6, hme3] at u5
      let mf := Function.update me 6 (4 * u * n + 159 + 4 * n)
      have hmfB : MemB n mf := memB_update hmeB (by have h1 : 4 * (u + 1) * n = 4 * u * n + 4 * n := (by ring); clear * - hu_n_vb h1; omega)
      have u6 := Exec.add (P := P_prog) (B := valBound n) (m := mf) hc_after.seq_right.seq_left (by omega) (by omega) (by omega) (hmfB _) (hmfB _)
      rw [show mf 7 = 4 * u + 159 by dsimp only [mf]; rw [Function.update_of_ne (by omega), hme7],
          show mf 15 = 4 by dsimp only [mf]; rw [Function.update_of_ne (by omega), hme15]] at u6
      let mg := Function.update mf 7 (4 * u + 159 + 4)
      have hmgB : MemB n mg := memB_update hmfB (by clear * - hun h10nn; nlinarith)
      have u7 := Exec.add (P := P_prog) (B := valBound n) (m := mg) hc_after.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmgB _) (hmgB _)
      rw [show mg 8 = 2 * u * n + 24 by dsimp only [mg, mf]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hme8],
          show mg 4 = 2 * n by dsimp only [mg, mf]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hme4]] at u7
      let mh := Function.update mg 8 (2 * u * n + 24 + 2 * n)
      have hmhB : MemB n mh := memB_update hmgB (by have h1 : 2 * (u + 1) * n = 2 * u * n + 2 * n := (by ring); have h2 : 2 * (u + 1) * n ≤ 4 * (u + 1) * n := Nat.mul_le_mul_right n (by omega); clear * - hu_n_vb h1 h2; omega)
      have u8 := Exec.sub (P := P_prog) (B := valBound n) (m := mh) hc_after.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (hmhB _) (hmhB _)
      rw [show mh 5 = n - u by dsimp only [mh, mg, mf]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hme5],
          show mh 2 = 1 by dsimp only [mh, mg, mf]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hme2]] at u8
      let mi := Function.update mh 5 (n - u - 1)
      have hmi_ag : ∀ a, a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 8 → mi a = me a := fun a h5a h6a h7a h8a => by
        dsimp only [mi, mh, mg, mf]; rw [Function.update_of_ne h5a, Function.update_of_ne h8a, Function.update_of_ne h7a, Function.update_of_ne h6a]
      let uSteps := 1 + (1 + (1 + (1 + (sv + (1 + (1 + (1 + 1)))))))
      refine ⟨mi, uSteps, by dsimp only [uSteps]; linarith [hsv],
        by convert u1.seq (u2.seq (u3.seq (u4.seq (ewv.seq (u5.seq (u6.seq (u7.seq u8))))))) using 1; simp [Stmt.seqs, Stmt.len],
        by rw [hmi_ag 1 (by omega) (by omega) (by omega) (by omega), hme1],
        ⟨u + 1, by omega, memB_update hmhB (by omega),
         by rw [hmi_ag 0 (by omega) (by omega) (by omega) (by omega), hme0],
         by rw [hmi_ag 1 (by omega) (by omega) (by omega) (by omega), hme1],
         by rw [hmi_ag 2 (by omega) (by omega) (by omega) (by omega), hme2],
         by rw [hmi_ag 3 (by omega) (by omega) (by omega) (by omega), hme3],
         by rw [hmi_ag 4 (by omega) (by omega) (by omega) (by omega), hme4],
         by rw [hmi_ag 15 (by omega) (by omega) (by omega) (by omega), hme15],
         by rw [hmi_ag 16 (by omega) (by omega) (by omega) (by omega), hme16],
         by simp [mi]; omega,
         by dsimp only [mi, mh, mg]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [mf]; ring,
         by dsimp only [mi, mh]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [mg]; ring,
         by dsimp only [mi]; rw [Function.update_of_ne (by omega)]; simp [mh]; ring,
         by rw [hmi_ag 20 (by omega) (by omega) (by omega) (by omega), hme20],
         by rw [hmi_ag 22 (by omega) (by omega) (by omega) (by omega), hme22],
         fun i j hi => by
          rw [hmi_ag _ (by omega) (by omega) (by omega) (by omega)]
          by_cases hiu : i.val = u
          · have hieq : i = uf := Fin.ext hiu; subst hieq; exact hmeDoneV j
          · exact hmeDoneU i j (by omega),
         fun r hr => by rw [hmi_ag _ (by omega) (by omega) (by omega) (by omega)]; exact hmeEvHi r hr,
         fun addr ha hodd => by rw [hmi_ag addr (by omega) (by omega) (by omega) (by omega)]; exact hmeOdd addr ha hodd⟩,
        by simp [mi]; omega⟩)
    n m13 hInvU_0 (by dsimp only [m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m10])
  rcases hwu with ⟨m14, su, hsu, ewu, ⟨ku, hku, hm14B, _, _, _, _, _, _, _, hm14_5, _, _, _, hm14_20, hm14_22, hm14_DoneU, hm14_EvHi, hm14_Odd⟩, hm14_5z⟩
  have hku_eq : ku = n := by clear * - hku hm14_5 hm14_5z; omega
  rw [hku_eq] at hm14_DoneU
  -- Final: .const 0 0; .const 2 20
  have e15 := Exec.const (P := P_prog) (B := valBound n) (m := m14) hc13.seq_right.seq_left (by omega) (by omega)
  let m15 := Function.update m14 0 0
  have e16 := Exec.const (P := P_prog) (B := valBound n) (m := m15) hc13.seq_right.seq_right (by omega) (by omega)
  let m16 := Function.update m15 2 20
  let totSteps := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (su + (1 + 1))))))))))))))
  have htot_le : totSteps ≤ 12 * n * n + 10 * n + 30 := by
    dsimp only [totSteps]; clear * - hsu; nlinarith
  have e_all : Exec P_prog base progWriteCompEvenBank.len (valBound n) m m16 totSteps := by
    have e_t2 := e10.seq (e11.seq (e12.seq (e13.seq (ewu.seq (e15.seq e16)))))
    convert e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e_t2)))))))) using 1
    simp [progWriteCompEvenBank, Stmt.seqs, Stmt.len]
  refine ⟨m16, totSteps, htot_le, e_all, memB_update (memB_update hm14B (by omega)) (by omega),
    ⟨by dsimp only [RAMReloc.rZ, m16]; rw [Function.update_of_ne (by omega)]; simp [m15],
     by simp [RAMReloc.rBase, m16],
     fun r => by
      unfold RAMReloc.physOff
      dsimp only [m16, m15]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      match r with
      | 0 => simp [hm14_20, Lemma6RAM.encodeGraph_getD_zero]
      | 1 => simp [hm14_22, Lemma6RAM.encodeGraph_getD_one]
      | k + 2 =>
        by_cases hk : k < n * n
        · have hpos : 0 < n := Nat.pos_of_ne_zero (fun hn0 => by rw [hn0, Nat.mul_zero] at hk; exact Nat.not_lt_zero _ hk)
          have hu : k / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hv : k % n < n := Nat.mod_lt k hpos
          let uf : Fin n := ⟨k / n, hu⟩
          let vf : Fin n := ⟨k % n, hv⟩
          have hk_eq : k + 2 = 2 + uf.val * n + vf.val := by
            have := Nat.div_add_mod k n; dsimp [uf, vf]; linarith
          rw [hk_eq, Lemma6RAM.encodeGraph_adj]
          exact hm14_DoneU uf vf uf.isLt
        · rw [hm14_EvHi (k + 2) (by omega)]
          unfold inputMem
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [Lemma6RAM.encodeGraph_length]; omega)]
          simp⟩,
    fun addr ha hodd => by
      dsimp only [m16, m15]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hm14_Odd addr ha hodd⟩

/-! ## Section 4: Main Theorem Proof for `CountingLinExt33.theorem_1` -/

def preTheorem1 : Stmt :=
  .seq progSaveOrderToOdd
    (.seq progLoadOrderAndClose
      (.seq progSaveRToQuadOdd
        (.seq progZeroEvenBank progWriteCompEvenBank)))

lemma preTheorem1_len : preTheorem1.len = 235 := by
  simp only [preTheorem1, Stmt.len, progSaveOrderToOdd_len, progLoadOrderAndClose_len,
    progSaveRToQuadOdd_len, progZeroEvenBank_len, progWriteCompEvenBank_len]

set_option maxHeartbeats 2000000 in
theorem theorem_1_proved :
    CountsInStarTime (fun _ _ => True) (fun n _ => (33 : ℝ) ^ ((n : ℝ) / 6)) := by
  apply countsInStarTime_of_time_only
  · intro n _ _
    exact Real.one_le_rpow (by norm_num) (by positivity)
  · rcases CountingLinExt33.lemma_6 with ⟨prog6, c6, d6, h6⟩
    let prog := twoStageProg preTheorem1 progCopyEvenBToOddTmpB prog6 postInnerProg
    let midBase := preTheorem1.len + 1
    let endBase := midBase + progCopyEvenBToOddTmpB.len + 1
    let base1 := endBase + 2
    let base2 := base1 + 4 * prog6.length + 1
    let cf1 := RAMReloc.costFactor base1 prog6.length
    let cf2 := RAMReloc.costFactor base2 postInnerProg.length
    let d := max d6 10
    let c := 1000000000 + cf1 * (c6 + 10) + cf2 * 5000000 +
        logLen base1 + logLen midBase + logLen base2 + logLen endBase
    refine ⟨prog, c, d, ?_⟩
    intro n P a hval _
    have h2M := valBound_ge_2M n
    have hlogVB := logLen_valBound_le n
    have hlogEC : logLen (extensionCount P) ≤ 40 * (n + 1) ^ 2 :=
      le_trans (logLen_mono (extensionCount_le_valBound' P)) hlogVB
    let R_cl : Fin n → Fin n → Bool := if a.closed then a.edge else boolClosure a.edge
    have hR_cl : ∀ u v, R_cl u v = true ↔ P.lt u v := by
      intro u v; unfold ValidInput at hval; dsimp only [R_cl]
      split_ifs with hcl
      · rw [if_pos hcl] at hval; exact hval u v
      · rw [if_neg hcl] at hval; exact hval u v
    let a_cl : OrderInput n := ⟨true, R_cl⟩
    have hval_cl : ValidInput P a_cl := by unfold ValidInput; simpa [a_cl] using hR_cl
    -- 1. Execute `preTheorem1`
    have hc_pre := twoStage_contains_pre preTheorem1 progCopyEvenBToOddTmpB prog6 postInnerProg
    rcases hoare_saveOrderToOdd (P_prog := prog) (base := 0) a (by omega)
        hc_pre.seq_left (inputMem (encodeOrder a)) rfl with
      ⟨m1, t1, ht1, e1, hm1B, hm1Odd, _, hm1Hi0⟩
    rcases hoare_loadOrderAndClose (P_prog := prog) (base := 72) a hval (m0 := m1) (by omega)
        (by simpa [progSaveOrderToOdd_len] using hc_pre.seq_right.seq_left)
        m1 ⟨hm1B, hm1Odd, fun _ => rfl⟩ with
      ⟨m2, t2, ht2, e2, hm2B, hm2N, hm2R, hm2Hi⟩
    have hm2Ev0 : ∀ addr, tmpB n ≤ addr → addr % 2 = 0 → m2 addr = 0 := fun addr ha _ => by
      rw [hm2Hi addr ha]; exact hm1Hi0 addr (by unfold tmpB tmpBase at ha; nlinarith)
    rcases hoare_saveRToQuadOdd (P_prog := prog) (base := 150) (R := R_cl) (by omega)
        (by simpa [progSaveOrderToOdd_len, progLoadOrderAndClose_len] using hc_pre.seq_right.seq_right.seq_left)
        m2 ⟨hm2B, hm2N, hm2R, hm2Ev0⟩ with
      ⟨m3, t3, ht3, e3, hm3B, hm3_6, hm3Quad, hm3Ev0⟩
    rcases hoare_zeroEvenBank (P_prog := prog) (base := 179) (m0 := m3) (by omega)
        (by simpa [progSaveOrderToOdd_len, progLoadOrderAndClose_len, progSaveRToQuadOdd_len] using hc_pre.seq_right.seq_right.seq_right.seq_left)
        m3 ⟨hm3B, hm3_6, hm3Ev0, fun _ => rfl⟩ with
      ⟨m4, t4, ht4, e4, hm4B, hm4_6, hm4Ev0, hm4Odd⟩
    have hm4R_quad : ∀ u v : Fin n, m4 (4 * (2 + u.val * n + v.val) + 151) = if R_cl u v then 1 else 0 := fun u v => by
      have huv : u.val * n + v.val < n * n := by
        have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
        have h2 : (u.val + 1) * n = u.val * n + n := by ring
        have := v.isLt; omega
      rw [hm4Odd _ (by omega) (by omega), hm3Quad (2 + u.val * n + v.val) (by omega), encodeOrder_edge]
    rcases hoare_writeCompEvenBank (P_prog := prog) (base := 200) (P := P) (R := R_cl) (m0 := m4) hR_cl (by omega)
        (by simpa [progSaveOrderToOdd_len, progLoadOrderAndClose_len, progSaveRToQuadOdd_len, progZeroEvenBank_len] using hc_pre.seq_right.seq_right.seq_right.seq_right)
        m4 ⟨hm4B, hm4_6, hm4Ev0, hm4R_quad, fun _ => rfl⟩ with
      ⟨m5, t5, ht5, e5, hm5B, hm5BM, hm5Odd⟩
    have hm5Quad : ∀ k < 2 + n * n, m5 (4 * k + 151) = inputMem (encodeOrder a_cl) k := fun k hk => by
      rw [hm5Odd _ (by omega) (by omega), hm4Odd _ (by omega) (by omega)]; exact hm3Quad k hk
    have ePre : Exec prog 0 preTheorem1.len (valBound n) (inputMem (encodeOrder a)) m5 (t1 + (t2 + (t3 + (t4 + t5)))) := by
      have e45 := e4.seq (by convert e5 using 1; simp [progZeroEvenBank_len])
      have e345 := e3.seq (by convert e45 using 1; simp [progSaveRToQuadOdd_len])
      have e2345 := e2.seq (by convert e345 using 1; simp [progLoadOrderAndClose_len])
      convert e1.seq (by convert e2345 using 1; simp [progSaveOrderToOdd_len]) using 1
      simp [preTheorem1, Stmt.len, progSaveOrderToOdd_len, progLoadOrderAndClose_len,
        progSaveRToQuadOdd_len, progZeroEvenBank_len, progWriteCompEvenBank_len]
    have htPre : t1 + (t2 + (t3 + (t4 + t5))) ≤ 12 * n * n * n + 100 * n * n + 100 * n + 700 := by
      clear * - ht1 ht2 ht3 ht4 ht5; nlinarith
    -- 2. Apply `haltsWithin_twoStage`
    have hSub1 := (h6 n (comparability P)).1
    let B_exp_r : ℝ := (33 : ℝ) ^ ((n : ℝ) / 6)
    have hB_exp_ge1 : (1 : ℝ) ≤ B_exp_r := Real.one_le_rpow (by norm_num) (by positivity)
    let tsCap : ℕ := ⌊((n : ℝ) + 1) * B_exp_r⌋₊
    let sub2Budget := ((1 + tsCap) *
        (17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800)) * (8 * logLen (valBound n))
    have hts := haltsWithin_twoStage
      (pre := preTheorem1) (mid := progCopyEvenBToOddTmpB) (sub1 := prog6) (sub2 := postInnerProg)
      (tMid := 16 * n + 30) (sub2Budget := sub2Budget) (ans := extensionCount P)
      ePre hm5BM hSub1 (by
        intro m6 sub1Out hbm6 hQ1 hPres1
        rcases hQ1 with ⟨B, R_f, C_f, f, hdec, hout⟩
        have hB_ant : Antichain P B := fun u hu v hv huv =>
          hdec.independent u hu v hv (Or.inl huv)
        have hm6_151 : m6 151 = n := by
          rw [hPres1 151 (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          have := hm5Quad 0 (by omega); simpa [encodeOrder_getD_zero] using this
        have hm6_B : ∀ v : Fin n, m6 (2 * v.val + 20) = if v ∈ B then 1 else 0 := fun v => by
          have := hbm6.2.2 v.val; unfold RAMReloc.physOff at this; rw [this]
          have hout' : OutputIs sub1Out (indicator B ++ (indicator R_f ++ indicator C_f ++ tabulate (fun v => (f v : ℕ)))) := by
            simpa [List.append_assoc] using hout
          exact outputIs_indicator_getD hout' v
        have hm6_Od : ∀ r, m6 (2 * r + 21) ≤ valBound n := fun r => by
          rw [hPres1 (2 * r + 21) (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          exact hm5B (2 * r + 21)
        rcases hoare_copyEvenBToOddTmpB (P_prog := prog) (base := preTheorem1.len + 1) (B := B) (m0 := m6)
            (by rw [preTheorem1_len]; omega)
            (twoStage_contains_mid preTheorem1 progCopyEvenBToOddTmpB prog6 postInnerProg)
            m6 ⟨hm6_151, hm6_B, hm6_Od, fun _ => rfl⟩ with
          ⟨m7, tMid', htMid', eMid, hm7_0, hm7_2, hm7_Od, hm7_tmpB, hm7_Fr⟩
        let vmem : ℕ → ℕ := fun r => m7 (2 * r + 21)
        have hbm7 : RAMReloc.BankMatchOff 21 vmem m7 := ⟨hm7_0, hm7_2, fun _ => rfl⟩
        have hvOrd : ∀ k < 2 + n * n, vmem (2 * k + 65) = inputMem (encodeOrder a_cl) k := fun k hk => by
          dsimp only [vmem]
          have haddr : 2 * (2 * k + 65) + 21 = 4 * k + 151 := by ring
          rw [haddr, hm7_Fr (4 * k + 151) (by omega) (by omega) (fun v => by clear * - hk; unfold tmpB tmpBase; nlinarith),
              hPres1 (4 * k + 151) (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          exact hm5Quad k hk
        rcases haltsWithin_postInnerProg a_cl hval_cl hB_ant hm7_Od hvOrd hm7_tmpB with
          ⟨P', hP'_or, hP'_card, hSub2_raw⟩
        have hcomp : comparability P' = comparability P := by
          rcases hP'_or with rfl | rfl
          · rfl
          · exact comparability_dualOrder P
        have hdec' : IsFlowDecomposition (comparability P') B R_f C_f f := hcomp.symm ▸ hdec
        have hB' : Antichain P' B := by
          rcases hP'_or with rfl | rfl
          · exact hB_ant
          · exact (duality n P B).2.1.mpr hB_ant
        rcases CountingLinExt33.lemma_7_partition n (comparability P') C_f f hdec'.starMap with ⟨blocks, hblocks⟩
        have hns := CountingLinExt33.neighborhood_split n P' B hB'
        have hR_card : R_f.card = (lowerCore P' B).card + (upperCore P' B).card := by
          rw [hdec'.neighborhood, ← hns.2.1, Finset.card_union_of_disjoint hns.2.2]
        have hts_real : (totalStates P' B : ℝ) ≤ ((n : ℝ) + 1) * B_exp_r :=
          CountingLinExt33.total_state_bound n P' B R_f C_f f hdec' blocks hblocks (by omega)
        have hts_le : totalStates P' B ≤ tsCap := Nat.le_floor hts_real
        have hSub2 : HaltsWithin postInnerProg vmem sub2Budget (fun m => m 0 = extensionCount P) := by
          rcases hSub2_raw with ⟨t, hh, hc, hq⟩
          refine ⟨t, hh, le_trans hc (Nat.mul_le_mul_right _ ?_), hq⟩
          unfold postInnerSteps
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hts_le 1)
        exact ⟨m7, vmem, tMid', htMid', eMid, hbm7, hSub2⟩)
    -- 3. Bound total cost by `⌊polyBound c d n * (33 : ℝ) ^ ((n : ℝ) / 6)⌋₊`
    rcases hts with ⟨t_tot, hh_tot, hc_tot, hq_tot⟩
    refine ⟨t_tot, hh_tot, le_trans hc_tot ?_, hq_tot⟩
    have hnp : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ d := Nat.pow_le_pow_right hnp (le_trans (by omega : 2 ≤ 10) (le_max_right _ _))
    have hpow5 : (n + 1) ^ 5 ≤ (n + 1) ^ d := Nat.pow_le_pow_right hnp (le_trans (by omega : 5 ≤ 10) (le_max_right _ _))
    have hpow8 : (n + 1) ^ 8 ≤ (n + 1) ^ d := Nat.pow_le_pow_right hnp (le_trans (by omega : 8 ≤ 10) (le_max_right _ _))
    have hd6_d : (n + 1) ^ d6 ≤ (n + 1) ^ d := Nat.pow_le_pow_right hnp (le_max_left _ _)
    have hfloor_c6 : ⌊polyBound c6 d6 n⌋₊ ≤ c6 * (n + 1) ^ d := by
      have hcast : ((c6 * (n + 1) ^ d6 : ℕ) : ℝ) = polyBound c6 d6 n := by unfold polyBound; push_cast; ring
      rw [← hcast, Nat.floor_natCast]; exact Nat.mul_le_mul_left c6 hd6_d
    have hlog0 : logLen 0 = 1 := by decide
    have hlog21 : logLen 21 = 6 := by decide
    have hpre_cost : (t1 + (t2 + (t3 + (t4 + t5)))) * (8 * logLen (valBound n)) ≤ 400000 * (n + 1) ^ 5 := by
      have h1 : t1 + (t2 + (t3 + (t4 + t5))) ≤ 1000 * (n + 1) ^ 3 := by
        clear * - htPre
        have : (n + 1) ^ 3 = n * n * n + 3 * n * n + 3 * n + 1 := by ring
        nlinarith
      calc (t1 + (t2 + (t3 + (t4 + t5)))) * (8 * logLen (valBound n))
          ≤ (1000 * (n + 1) ^ 3) * (8 * (40 * (n + 1) ^ 2)) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 hlogVB)
        _ = 320000 * (n + 1) ^ 5 := by ring
        _ ≤ 400000 * (n + 1) ^ 5 := by omega
    have hmid_cost : (16 * n + 30) * (8 * logLen (valBound n)) ≤ 100000 * (n + 1) ^ 5 := by
      have h1 : 16 * n + 30 ≤ 30 * (n + 1) ^ 3 := by
        clear * -
        have : (n + 1) ^ 3 = n * n * n + 3 * n * n + 3 * n + 1 := by ring
        nlinarith
      calc (16 * n + 30) * (8 * logLen (valBound n))
          ≤ (30 * (n + 1) ^ 3) * (8 * (40 * (n + 1) ^ 2)) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 hlogVB)
        _ = 9600 * (n + 1) ^ 5 := by ring
        _ ≤ 100000 * (n + 1) ^ 5 := by omega
    have hpoly5 : 17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800 ≤ 5000 * (n + 1) ^ 5 := by
      have : n ^ 2 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 2) (Nat.pow_le_pow_right hnp (by omega))
      have : n ^ 3 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 3) (Nat.pow_le_pow_right hnp (by omega))
      have : n ^ 4 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 4) (Nat.pow_le_pow_right hnp (by omega))
      have : n ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ n) 5
      have : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 (n + 1) hnp
      have : n ≤ (n + 1) ^ 5 := le_trans (Nat.le_succ n) (le_self_pow₀ (by omega) (by omega))
      omega
    have hsub2_nat : sub2Budget ≤ (1 + tsCap) * (1600000 * (n + 1) ^ 7) := by
      dsimp only [sub2Budget]
      calc (1 + tsCap) * (17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800) * (8 * logLen (valBound n))
          ≤ (1 + tsCap) * (5000 * (n + 1) ^ 5) * (8 * (40 * (n + 1) ^ 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hpoly5) (Nat.mul_le_mul_left 8 hlogVB)
        _ = (1 + tsCap) * (1600000 * (n + 1) ^ 7) := by ring
    apply Nat.le_floor
    have hX_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d * B_exp_r := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le h1 hB_exp_ge1
    have hpow2_r : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ d * B_exp_r := by
      have h1 : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ (((n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hpow2
      have h2 : (((n + 1) ^ d : ℕ) : ℝ) = ((n : ℝ) + 1) ^ d := by push_cast; ring
      have h3 : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ d * B_exp_r := le_mul_of_one_le_right (by positivity) hB_exp_ge1
      linarith
    have hpow5_r : (((n + 1) ^ 5 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ d * B_exp_r := by
      have h1 : (((n + 1) ^ 5 : ℕ) : ℝ) ≤ (((n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hpow5
      have h2 : (((n + 1) ^ d : ℕ) : ℝ) = ((n : ℝ) + 1) ^ d := by push_cast; ring
      have h3 : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ d * B_exp_r := le_mul_of_one_le_right (by positivity) hB_exp_ge1
      linarith
    have hpre_r : (((t1 + (t2 + (t3 + (t4 + t5)))) * (8 * logLen (valBound n)) : ℕ) : ℝ) ≤ 400000 * (((n : ℝ) + 1) ^ d * B_exp_r) := by
      have h1 : (((t1 + (t2 + (t3 + (t4 + t5)))) * (8 * logLen (valBound n)) : ℕ) : ℝ) ≤ 400000 * (((n + 1) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hpre_cost
      linarith
    have hmid_r : (((16 * n + 30) * (8 * logLen (valBound n)) : ℕ) : ℝ) ≤ 100000 * (((n : ℝ) + 1) ^ d * B_exp_r) := by
      have h1 : (((16 * n + 30) * (8 * logLen (valBound n)) : ℕ) : ℝ) ≤ 100000 * (((n + 1) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hmid_cost
      linarith
    have hec_r : ((logLen (extensionCount P) : ℕ) : ℝ) ≤ 40 * (((n : ℝ) + 1) ^ d * B_exp_r) := by
      have h1 : ((logLen (extensionCount P) : ℕ) : ℝ) ≤ 40 * (((n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hlogEC
      linarith
    have hsub1_r : ((cf1 * (⌊polyBound c6 d6 n⌋₊ + 1) : ℕ) : ℝ) ≤ (cf1 : ℝ) * ((c6 : ℝ) + 10) * (((n : ℝ) + 1) ^ d * B_exp_r) := by
      have h1 : ((⌊polyBound c6 d6 n⌋₊ : ℕ) : ℝ) ≤ (c6 : ℝ) * ((n : ℝ) + 1) ^ d := by
        have : ((⌊polyBound c6 d6 n⌋₊ : ℕ) : ℝ) ≤ ((c6 * (n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hfloor_c6
        push_cast at this; linarith
      have h2 : (c6 : ℝ) * ((n : ℝ) + 1) ^ d ≤ (c6 : ℝ) * (((n : ℝ) + 1) ^ d * B_exp_r) := by
        rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hB_exp_ge1
      have h3 : ((⌊polyBound c6 d6 n⌋₊ : ℕ) : ℝ) + 1 ≤ ((c6 : ℝ) + 10) * (((n : ℝ) + 1) ^ d * B_exp_r) := by linarith
      push_cast
      have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) cf1)
      linarith
    have hsub2_r : ((cf2 * (sub2Budget + 1) : ℕ) : ℝ) ≤ (cf2 : ℝ) * 5000000 * (((n : ℝ) + 1) ^ d * B_exp_r) := by
      have htsCap_r : (tsCap : ℝ) ≤ ((n : ℝ) + 1) * B_exp_r := Nat.floor_le (by positivity)
      have h1ts_r : (1 : ℝ) + (tsCap : ℝ) ≤ 2 * (((n : ℝ) + 1) * B_exp_r) := by
        have : (1 : ℝ) ≤ ((n : ℝ) + 1) * B_exp_r := one_le_mul_of_one_le_of_one_le (by linarith) hB_exp_ge1
        linarith
      have hsub2_cast : (sub2Budget : ℝ) ≤ ((1 : ℝ) + (tsCap : ℝ)) * (1600000 * ((n : ℝ) + 1) ^ 7) := by
        have : (sub2Budget : ℝ) ≤ (((1 + tsCap) * (1600000 * (n + 1) ^ 7) : ℕ) : ℝ) := by exact_mod_cast hsub2_nat
        push_cast at this; linarith
      have hprod_r : ((1 : ℝ) + (tsCap : ℝ)) * (1600000 * ((n : ℝ) + 1) ^ 7) ≤ 3200000 * (((n : ℝ) + 1) ^ 8 * B_exp_r) := by
        have := mul_le_mul_of_nonneg_right h1ts_r (by positivity : (0 : ℝ) ≤ 1600000 * ((n : ℝ) + 1) ^ 7)
        calc ((1 : ℝ) + (tsCap : ℝ)) * (1600000 * ((n : ℝ) + 1) ^ 7)
            ≤ 2 * (((n : ℝ) + 1) * B_exp_r) * (1600000 * ((n : ℝ) + 1) ^ 7) := this
          _ = 3200000 * (((n : ℝ) + 1) ^ 8 * B_exp_r) := by ring
      have hpow8_r : ((n : ℝ) + 1) ^ 8 * B_exp_r ≤ ((n : ℝ) + 1) ^ d * B_exp_r := by
        have h1 : (((n + 1) ^ 8 : ℕ) : ℝ) ≤ (((n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hpow8
        push_cast at h1
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hsb1 : (sub2Budget : ℝ) + 1 ≤ 5000000 * (((n : ℝ) + 1) ^ d * B_exp_r) := by linarith
      push_cast
      have := mul_le_mul_of_nonneg_left hsb1 (Nat.cast_nonneg (α := ℝ) cf2)
      linarith
    have hlog_l1 : ((logLen base1 : ℕ) : ℝ) ≤ (logLen base1 : ℝ) * (((n : ℝ) + 1) ^ d * B_exp_r) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
    have hlog_l2 : ((logLen midBase : ℕ) : ℝ) ≤ (logLen midBase : ℝ) * (((n : ℝ) + 1) ^ d * B_exp_r) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
    have hlog_l3 : ((logLen base2 : ℕ) : ℝ) ≤ (logLen base2 : ℝ) * (((n : ℝ) + 1) ^ d * B_exp_r) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
    have hlog_l4 : ((logLen endBase : ℕ) : ℝ) ≤ (logLen endBase : ℝ) * (((n : ℝ) + 1) ^ d * B_exp_r) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
    have hpoly_eq : polyBound c d n * B_exp_r =
        (1000000000 + (cf1 : ℝ) * ((c6 : ℝ) + 10) + (cf2 : ℝ) * 5000000 +
          (logLen base1 : ℝ) + (logLen midBase : ℝ) + (logLen base2 : ℝ) + (logLen endBase : ℝ)) *
        (((n : ℝ) + 1) ^ d * B_exp_r) := by
      unfold polyBound; dsimp only [c]; push_cast; ring
    have hgoal_real :
        ((t1 + (t2 + (t3 + (t4 + t5)))) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base1) +
         cf1 * (⌊polyBound c6 d6 n⌋₊ + 1) +
         (1 + logLen 0 + logLen 0 + logLen midBase) +
         (16 * n + 30) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base2) +
         cf2 * (sub2Budget + 1) +
         (1 + logLen 0 + logLen 0 + logLen endBase) +
         (1 + logLen 0 + logLen 21 + logLen 0 + logLen (extensionCount P) + logLen 0 + logLen (extensionCount P)) : ℝ) ≤
        polyBound c d n * B_exp_r := by
      rw [hpoly_eq, hlog0, hlog21]
      push_cast at hpre_r hmid_r hec_r hsub1_r hsub2_r ⊢
      linarith
    have hcast_eq :
        (((t1 + (t2 + (t3 + (t4 + t5)))) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base1) +
         cf1 * (⌊polyBound c6 d6 n⌋₊ + 1) +
         (1 + logLen 0 + logLen 0 + logLen midBase) +
         (16 * n + 30) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base2) +
         cf2 * (sub2Budget + 1) +
         (1 + logLen 0 + logLen 0 + logLen endBase) +
         (1 + logLen 0 + logLen 21 + logLen 0 + logLen (extensionCount P) + logLen 0 + logLen (extensionCount P)) : ℕ) : ℝ) =
        ((t1 + (t2 + (t3 + (t4 + t5)))) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base1) +
         cf1 * (⌊polyBound c6 d6 n⌋₊ + 1) +
         (1 + logLen 0 + logLen 0 + logLen midBase) +
         (16 * n + 30) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base2) +
         cf2 * (sub2Budget + 1) +
         (1 + logLen 0 + logLen 0 + logLen endBase) +
         (1 + logLen 0 + logLen 21 + logLen 0 + logLen (extensionCount P) + logLen 0 + logLen (extensionCount P)) : ℝ) := by
      push_cast; rfl
    dsimp only [cf1, cf2, base2, base1, endBase, midBase, B_exp_r] at hgoal_real hcast_eq ⊢
    rw [hcast_eq]
    exact hgoal_real

end Theorem1Main

open CountingLinExt33.Main MinrankTW CountingLinExt33 in
theorem solution :
    CountsInStarTime (fun _ _ => True) (fun n _ => (33 : ℝ) ^ ((n : ℝ) / 6)) :=
  Theorem1Main.theorem_1_proved
