-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:54.919307+00:00
-- url     : https://prove2.me/submissions/0ec103f1-bcbc-4a8f-9906-6013f71fefd4

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_27.hex_92.Thm_OnlineRealSampling_Exact_proposition_5_1
import Theorems.hex_fa.hex_eb.Thm_OnlineRealSampling_Exact_proposition_5_3

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F8

@[simp] lemma bind_val {α β : Type} (x : Charged α) (f : α → Charged β) : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl

variable (w : ℕ) (O : OracleAccess) (ω : ℕ → Bool)

lemma adv_head (c : Config ISState) (h : c.st.pc = .head) :
    let c' := (intervalSample w).advance O w ω c
    (c'.st.pc = .ask ∨ (c'.st.pc = .done ∧ ∃ hh, c.st.hi = some hh ∧ hh ≤ c.st.lo)) ∧
    c'.st.t = c.st.t ∧ c'.st.qn = c.st.qn ∧ c'.st.qd = c.st.qd ∧ c'.st.lo = c.st.lo ∧
    c'.st.hi = c.st.hi ∧ c'.st.r = c.st.r ∧ c'.st.bs = c.st.bs ∧ c'.st.Z = c.st.Z ∧
    c'.st.M = c.st.M ∧ c'.pos = c.pos := by
  intro c'
  rcases hhi : c.st.hi with _ | hh
  · simp only [c', Machine.advance, intervalSample, isStep, h, hhi, Config.apply, bind_val, bigOp, pure]
    simp
  · simp only [c', Machine.advance, intervalSample, isStep, h, hhi, Config.apply, bind_val, bigOp, pure, ltZ]
    by_cases hlt : (c.st.lo : ℤ) < hh
    · simp [hlt, bind_val, addZ, shrZ, bigOp]
    · simp [hlt]; omega

lemma adv_ask (c : Config ISState) (h : c.st.pc = .ask) :
    (intervalSample w).advance O w ω c =
      c.apply (intervalSample w) (pure { c.st with ans := O.φ c.st.mid (c.st.t + 1), pc := .decide })
        0 (O.cost c.st.mid (c.st.t + 1) + 1) 1 := by
  simp only [Machine.advance, intervalSample, isStep, h]

lemma adv_bit (c : Config ISState) (h : c.st.pc = .bit) :
    let c' := (intervalSample w).advance O w ω c
    c'.st.pc = .head ∧ c'.st.t = c.st.t ∧ c'.st.r = c.st.r + 1 ∧
    c'.st.bs = 2 * c.st.bs + (if ω c.pos then 1 else 0) ∧ c'.st.Z = c.st.Z ∧ c'.st.M = c.st.M ∧
    c'.pos = c.pos + 1 ∧ c'.st.lo = c.st.lo ∧ c'.st.hi = c.st.hi ∧
    c'.st.qn = (c.st.Z : ℤ) * 2 ^ (c.st.r + 1) + (2 * c.st.bs + (if ω c.pos then 1 else 0) : ℕ) ∧
    c'.st.qd = (c.st.M : ℤ) * 2 ^ (c.st.r + 1) := by
  intro c'
  simp only [c', Machine.advance, intervalSample, isStep, h, Config.apply, bind_val, bigOp, pure, shlZ, addZ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try trivial) <;> split_ifs <;> simp <;> first | omega | ring

lemma adv_done (c : Config ISState) (h : c.st.pc = .done) :
    (intervalSample w).advance O w ω c = c := by
  simp only [Machine.advance, intervalSample, isStep, h]


lemma decide_step (w : ℕ) (s : ISState) (hpc : s.pc = .decide) :
    ∃ nx, isStep w s = .compute nx ∧
      (nx.val.pc = .head ∨ nx.val.pc = .bit) ∧ nx.val.r = s.r ∧ nx.val.bs = s.bs ∧
      nx.val.Z = s.Z ∧ nx.val.M = s.M ∧
      (nx.val.t = s.t ∨ (nx.val.t = s.t + 1 ∧ ¬ ((s.ans + 1) * s.qd ≤ s.qn * 2 ^ (s.t + 1)) ∧
          ¬ (s.qn * 2 ^ (s.t + 1) + 4 * s.qd ≤ (s.ans - 1) * s.qd))) := by
  refine ⟨_, by simp only [isStep, hpc]; rfl, ?_⟩
  by_cases h1 : (s.ans + 1) * s.qd ≤ s.qn * 2 ^ (s.t + 1)
  · simp [bind_val, bigOp, pow2, addZ, mulZ, leZ, h1]
  by_cases h2 : s.qn * 2 ^ (s.t + 1) + 4 * s.qd ≤ (s.ans - 1) * s.qd
  · simp [bind_val, bigOp, pow2, addZ, mulZ, leZ, subZ, h1, h2]
  by_cases h3 : bitLen (s.M : ℤ) ≤ s.t + 1
  · simp [bind_val, bigOp, pow2, addZ, mulZ, leZ, subZ, bitLengthZ, h1, h2, h3]
  · simp only [bind_val, pure_val, bigOp, pow2, addZ, mulZ, leZ, subZ, bitLengthZ, shlZ,
      decide_eq_true_eq, h1, h2, h3, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | exact Or.inl rfl | simp [h1, h2]

lemma bv_add (ω : ℕ → Bool) (t a b : ℕ) :
    bitsValue ω t (a + b) = bitsValue ω t a * 2 ^ b + bitsValue ω (t + a) b := by
  unfold bitsValue
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · simp
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [show t + (a + j) = t + a + j by omega]
    split_ifs
    · congr 1; omega
    · rfl

lemma bv_one (ω : ℕ → Bool) (t : ℕ) : bitsValue ω t 1 = if ω t then 1 else 0 := by
  unfold bitsValue; rw [Finset.sum_range_one]; simp

lemma bv_lt (ω : ℕ → Bool) (s m : ℕ) : bitsValue ω s m < 2 ^ m := by
  induction m with
  | zero => simp [bitsValue]
  | succ m ih =>
    rw [bv_add, bv_one, pow_succ]
    split_ifs <;> omega

lemma bv_succ (ω : ℕ → Bool) (n : ℕ) :
    bitsValue ω 0 (n + 1) = 2 * bitsValue ω 0 n + (if ω n then 1 else 0) := by
  rw [bv_add, bv_one, zero_add]; ring

lemma bv_div (ω : ℕ → Bool) (s r : ℕ) (h : s ≤ r) :
    Int.fdiv (bitsValue ω 0 r : ℤ) (2 ^ (r - s)) = bitsValue ω 0 s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show s + d - s = d by omega, bv_add]
  have hl := bv_lt ω (0 + s) d
  rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by positivity)), sub_zero]
  push_cast
  rw [add_comm, Int.add_mul_ediv_right _ _ (by positivity),
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hl), zero_add]

lemma bitReal_nn (b : Bool) : 0 ≤ bitReal b := by unfold bitReal; split_ifs <;> norm_num
lemma bitReal_le (b : Bool) : bitReal b ≤ 1 := by unfold bitReal; split_ifs <;> norm_num

lemma summable_bits (ω : ℕ → Bool) : Summable (fun j : ℕ => bitReal (ω j) / 2 ^ (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (bitReal_nn _) (by positivity))
    (fun j => div_le_div_of_nonneg_right (bitReal_le _) (by positivity)) ?_
  have := (summable_geometric_two).mul_left (1/2 : ℝ)
  refine this.congr fun j => ?_
  rw [← pow_succ', one_div_pow]

lemma bv_real (ω : ℕ → Bool) (s : ℕ) :
    (bitsValue ω 0 s : ℝ) = ∑ j ∈ Finset.range s, bitReal (ω j) / 2 ^ (j + 1) * 2 ^ s := by
  unfold bitsValue
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  simp only [zero_add, bitReal]
  have : (2:ℝ) ^ s = 2 ^ (s - 1 - j) * 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
  split_ifs
  · rw [this]; push_cast; field_simp
  · simp

lemma coinFrac_split (ω : ℕ → Bool) (s : ℕ) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ 2 ^ s * coinFraction ω = bitsValue ω 0 s + τ := by
  have hs := summable_bits ω
  have hsplit := (hs.sum_add_tsum_nat_add s).symm
  refine ⟨2 ^ s * ∑' i, bitReal (ω (i + s)) / 2 ^ (i + s + 1), ?_, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (tsum_nonneg fun i => div_nonneg (bitReal_nn _) (by positivity))
  · have hs2 : Summable (fun i : ℕ => bitReal (ω (i + s)) / 2 ^ (i + s + 1)) :=
      (summable_nat_add_iff s).2 hs
    have hfun : (fun i : ℕ => (1:ℝ) / 2 ^ (i + s + 1)) = fun i => (1 / 2) ^ (s + 1) * (1 / 2) ^ i := by
      funext i; rw [← pow_add, one_div_pow]; ring_nf
    have hg : Summable (fun i : ℕ => (1:ℝ) / 2 ^ (i + s + 1)) := by
      rw [hfun]; exact (summable_geometric_two).mul_left _
    have hle : ∑' i, bitReal (ω (i + s)) / 2 ^ (i + s + 1) ≤ ∑' i : ℕ, (1:ℝ) / 2 ^ (i + s + 1) :=
      hs2.tsum_le_tsum (fun i => div_le_div_of_nonneg_right (bitReal_le _) (by positivity)) hg
    have heq : ∑' i : ℕ, (1:ℝ) / 2 ^ (i + s + 1) = 1 / 2 ^ s := by
      rw [hfun, tsum_mul_left, tsum_geometric_two, one_div_pow, pow_succ]; field_simp
    calc 2 ^ s * ∑' i, bitReal (ω (i + s)) / 2 ^ (i + s + 1) ≤ 2 ^ s * (1 / 2 ^ s) := by
          gcongr; rw [← heq]; exact hle
      _ = 1 := by field_simp
  · unfold coinFraction
    rw [hsplit, mul_add, bv_real, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-- ceilLog2Ratio characterisation. -/
lemma nat_size_bounds (n : ℕ) (hn : 0 < n) : 2 ^ (Nat.size n - 1) ≤ n ∧ n < 2 ^ Nat.size n := by
  refine ⟨?_, Nat.lt_size_self n⟩
  have hpos : 0 < Nat.size n := Nat.size_pos.2 hn
  exact Nat.lt_size.1 (by omega)


lemma clr_val (w : ℕ) (A B : ℤ) : (ceilLog2Ratio w A B).val =
    if (if 0 ≤ (bitLen A : ℤ) - bitLen B then decide (A ≤ B * 2 ^ ((bitLen A : ℤ) - bitLen B).toNat)
        else decide (A * 2 ^ (-((bitLen A : ℤ) - bitLen B)).toNat ≤ B)) = true
    then (bitLen A : ℤ) - bitLen B else (bitLen A : ℤ) - bitLen B + 1 := by
  unfold ceilLog2Ratio
  simp only [bind_val, pure_val, bitLengthZ, bigOp]
  by_cases h0 : (0:ℤ) ≤ (bitLen A : ℤ) - bitLen B
  · simp only [h0, ↓reduceIte, bind_val, pure_val, shlZ, leZ, bigOp]
  · simp only [h0, ↓reduceIte, bind_val, pure_val, shlZ, leZ, bigOp]

lemma clr_spec (w : ℕ) (A B : ℤ) (hA : 0 < A) (hB : 0 < B) :
    (A : ℝ) ≤ B * 2 ^ (ceilLog2Ratio w A B).val ∧
      (B : ℝ) * 2 ^ ((ceilLog2Ratio w A B).val - 1) < A := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, A = a := ⟨A.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, B = b := ⟨B.toNat, by omega⟩
  have ha : 0 < a := by exact_mod_cast hA
  have hb : 0 < b := by exact_mod_cast hB
  have hla : bitLen (a : ℤ) = Nat.size a := by simp [bitLen]
  have hlb : bitLen (b : ℤ) = Nat.size b := by simp [bitLen]
  obtain ⟨ha1, ha2⟩ := nat_size_bounds a ha
  obtain ⟨hb1, hb2⟩ := nat_size_bounds b hb
  have ha1' : (2:ℝ) ^ ((Nat.size a : ℤ) - 1) ≤ a := by
    rw [show (Nat.size a : ℤ) - 1 = ((Nat.size a - 1 : ℕ) : ℤ) by
      have := Nat.size_pos.2 ha; omega, zpow_natCast]; exact_mod_cast ha1
  have ha2' : (a : ℝ) < 2 ^ (Nat.size a : ℤ) := by rw [zpow_natCast]; exact_mod_cast ha2
  have hb1' : (2:ℝ) ^ ((Nat.size b : ℤ) - 1) ≤ b := by
    rw [show (Nat.size b : ℤ) - 1 = ((Nat.size b - 1 : ℕ) : ℤ) by
      have := Nat.size_pos.2 hb; omega, zpow_natCast]; exact_mod_cast hb1
  have hb2' : (b : ℝ) < 2 ^ (Nat.size b : ℤ) := by rw [zpow_natCast]; exact_mod_cast hb2
  set e : ℤ := (Nat.size a : ℤ) - Nat.size b with he
  -- ok ↔ a ≤ b * 2^e
  have hok : (if 0 ≤ e then decide ((a:ℤ) ≤ b * 2 ^ e.toNat)
        else decide ((a:ℤ) * 2 ^ (-e).toNat ≤ b)) = true ↔ (a : ℝ) ≤ b * 2 ^ e := by
    split_ifs with h0
    · rw [decide_eq_true_iff]
      have : (2:ℝ) ^ e = 2 ^ e.toNat := by
        rw [← zpow_natCast]; congr 1; omega
      rw [this]; exact_mod_cast Iff.rfl
    · rw [decide_eq_true_iff]
      have : (2:ℝ) ^ e = 1 / 2 ^ (-e).toNat := by
        rw [← zpow_natCast, one_div, ← zpow_neg]; congr 1; omega
      rw [this, mul_one_div, le_div_iff₀ (by positivity)]
      exact_mod_cast Iff.rfl
  rw [clr_val, hla, hlb, ← he]
  have h2 : (0:ℝ) < 2 := by norm_num
  generalize hcond : (if 0 ≤ e then decide ((a:ℤ) ≤ b * 2 ^ e.toNat)
        else decide ((a:ℤ) * 2 ^ (-e).toNat ≤ b)) = cnd at hok ⊢
  cases cnd
  · have hc' : ¬ (a : ℝ) ≤ b * 2 ^ e := fun h => absurd (hok.2 h) (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, by rw [show e + 1 - 1 = e by ring]; push Not at hc'; exact hc'⟩
    calc (a : ℝ) ≤ 2 ^ (Nat.size a : ℤ) := ha2'.le
      _ = 2 ^ ((Nat.size b : ℤ) - 1) * 2 ^ (e + 1) := by rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      _ ≤ b * 2 ^ (e + 1) := by gcongr
  · have hc' := hok.1 rfl
    simp only [↓reduceIte]
    refine ⟨hc', ?_⟩
    calc (b : ℝ) * 2 ^ (e - 1) < 2 ^ (Nat.size b : ℤ) * 2 ^ (e - 1) := by gcongr
      _ = 2 ^ ((Nat.size a : ℤ) - 1) := by rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      _ ≤ a := ha1'


lemma iter_succ' {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (s : σ) (n : ℕ) :
    A.iter O w ω s (n + 1) = A.advance O w ω (A.iter O w ω s n) :=
  Function.iterate_succ_apply' _ _ _

lemma adv_decide (w : ℕ) (O : OracleAccess) (ω : ℕ → Bool) (c : Config ISState) (h : c.st.pc = .decide) :
    let c' := (intervalSample w).advance O w ω c
    (c'.st.pc = .head ∨ c'.st.pc = .bit) ∧ c'.st.r = c.st.r ∧ c'.st.bs = c.st.bs ∧
      c'.st.Z = c.st.Z ∧ c'.st.M = c.st.M ∧ c'.pos = c.pos ∧
      (c'.st.t = c.st.t ∨ (c'.st.t = c.st.t + 1 ∧
        ¬ ((c.st.ans + 1) * c.st.qd ≤ c.st.qn * 2 ^ (c.st.t + 1)) ∧
        ¬ (c.st.qn * 2 ^ (c.st.t + 1) + 4 * c.st.qd ≤ (c.st.ans - 1) * c.st.qd))) := by
  obtain ⟨nx, hstep, h1, h2, h3, h4, h5, h6⟩ := decide_step w c.st h
  have hs : (intervalSample w).step c.st = .compute nx := hstep
  intro c'
  simp only [c', Machine.advance, hs, Config.apply]
  exact ⟨h1, h2, h3, h4, h5, by simp, h6⟩

lemma isStep_halt (w : ℕ) (s : ISState) (h : (isStep w s).isHalt = true) : s.pc = .done := by
  rcases hp : s.pc with _ | _ | _ | _ | _
  · rcases hh : s.hi with _ | _ <;> simp [isStep, hp, hh, Action.isHalt] at h
  all_goals first | rfl | simp [isStep, hp, Action.isHalt] at h

section IS
variable (w : ℕ) (O : OracleAccess) (ω : ℕ → Bool) (z M : ℕ)


lemma pred_decide (n : ℕ) (h : ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.pc = .decide) :
    ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc = .ask ∧ ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.t = ((intervalSample w).iter O w ω (ISState.init z M) n).st.t ∧ ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.qn = ((intervalSample w).iter O w ω (ISState.init z M) n).st.qn ∧
      ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.qd = ((intervalSample w).iter O w ω (ISState.init z M) n).st.qd ∧ ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.mid = ((intervalSample w).iter O w ω (ISState.init z M) n).st.mid ∧
      ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.ans = O.φ ((intervalSample w).iter O w ω (ISState.init z M) n).st.mid (((intervalSample w).iter O w ω (ISState.init z M) n).st.t + 1) := by
  rw [iter_succ'] at h ⊢
  rcases hp : ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc with _ | _ | _ | _ | _
  · rcases (adv_head w O ω _ hp).1 with h' | h' <;> simp_all
  · rw [adv_ask w O ω _ hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rcases (adv_decide w O ω _ hp).1 with h' | h' <;> simp_all
  · simp_all [(adv_bit w O ω _ hp).1]
  · rw [adv_done w O ω _ hp] at h; simp_all

lemma pred_ask (n : ℕ) (h : ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.pc = .ask) :
    ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc = .head ∧ ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.t = ((intervalSample w).iter O w ω (ISState.init z M) n).st.t ∧ ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.qn = ((intervalSample w).iter O w ω (ISState.init z M) n).st.qn ∧
      ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.qd = ((intervalSample w).iter O w ω (ISState.init z M) n).st.qd := by
  rw [iter_succ'] at h ⊢
  rcases hp : ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc with _ | _ | _ | _ | _
  · obtain ⟨-, h2, h3, h4, -⟩ := adv_head w O ω _ hp; exact ⟨rfl, h2, h3, h4⟩
  · rw [adv_ask w O ω _ hp] at h; simp_all [Config.apply]
  · rcases (adv_decide w O ω _ hp).1 with h' | h' <;> simp_all
  · simp_all [(adv_bit w O ω _ hp).1]
  · rw [adv_done w O ω _ hp] at h; simp_all

lemma pred_done (n : ℕ) (h : ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.pc = .done) (h' : ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc ≠ .done) :
    ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc = .head ∧ ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.lo = ((intervalSample w).iter O w ω (ISState.init z M) n).st.lo ∧ ∃ hh, ((intervalSample w).iter O w ω (ISState.init z M) n).st.hi = some hh ∧ hh ≤ ((intervalSample w).iter O w ω (ISState.init z M) n).st.lo := by
  rw [iter_succ'] at h ⊢
  rcases hp : ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc with _ | _ | _ | _ | _
  · obtain ⟨h1, -, -, -, h5, -⟩ := adv_head w O ω _ hp
    rcases h1 with h1 | ⟨-, h1⟩
    · simp_all
    · exact ⟨rfl, h5, h1⟩
  · rw [adv_ask w O ω _ hp] at h; simp_all [Config.apply]
  · rcases (adv_decide w O ω _ hp).1 with h1 | h1 <;> simp_all
  · simp_all [(adv_bit w O ω _ hp).1]
  · exact absurd hp h'

lemma t_succ_le (n : ℕ) : ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.t = ((intervalSample w).iter O w ω (ISState.init z M) n).st.t ∨ (((intervalSample w).iter O w ω (ISState.init z M) n).st.pc = .decide ∧
      ((intervalSample w).iter O w ω (ISState.init z M) (n + 1)).st.t = ((intervalSample w).iter O w ω (ISState.init z M) n).st.t + 1 ∧
      ¬ ((((intervalSample w).iter O w ω (ISState.init z M) n).st.ans + 1) * ((intervalSample w).iter O w ω (ISState.init z M) n).st.qd ≤ ((intervalSample w).iter O w ω (ISState.init z M) n).st.qn * 2 ^ (((intervalSample w).iter O w ω (ISState.init z M) n).st.t + 1)) ∧
      ¬ (((intervalSample w).iter O w ω (ISState.init z M) n).st.qn * 2 ^ (((intervalSample w).iter O w ω (ISState.init z M) n).st.t + 1) + 4 * ((intervalSample w).iter O w ω (ISState.init z M) n).st.qd ≤ (((intervalSample w).iter O w ω (ISState.init z M) n).st.ans - 1) * ((intervalSample w).iter O w ω (ISState.init z M) n).st.qd)) := by
  rw [iter_succ']
  rcases hp : ((intervalSample w).iter O w ω (ISState.init z M) n).st.pc with _ | _ | _ | _ | _
  · exact Or.inl (adv_head w O ω _ hp).2.1
  · rw [adv_ask w O ω _ hp]; exact Or.inl rfl
  · rcases (adv_decide w O ω _ hp).2.2.2.2.2.2 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, h1⟩
  · exact Or.inl (adv_bit w O ω _ hp).2.1
  · rw [adv_done w O ω _ hp]; exact Or.inl rfl

end IS

lemma undecided_close (F : ℝ) (φ : ℤ) (t : ℕ) (qn qd : ℤ) (Q : ℝ)
    (hφ : |F - (φ : ℝ) / 2 ^ (t + 1)| < 1 / 2 ^ (t + 1))
    (h1 : ¬ ((φ + 1) * qd ≤ qn * 2 ^ (t + 1)))
    (h2 : ¬ (qn * 2 ^ (t + 1) + 4 * qd ≤ (φ - 1) * qd))
    (hQ1 : (qn : ℝ) / qd ≤ Q) (hQ2 : Q ≤ (qn : ℝ) / qd + 2 / 2 ^ t) :
    F - 3 / 2 ^ t < Q ∧ Q < F + 3 / 2 ^ t := by
  push Not at h1 h2
  have hqdZ : 0 < qd := by nlinarith
  have hqd : (0 : ℝ) < qd := by exact_mod_cast hqdZ
  have hD : (0 : ℝ) < 2 ^ (t + 1) := by positivity
  have h1' : (qn : ℝ) * 2 ^ (t + 1) < (φ + 1) * qd := by exact_mod_cast h1
  have h2' : ((φ : ℝ) - 1) * qd < qn * 2 ^ (t + 1) + 4 * qd := by exact_mod_cast h2
  have e1 : (qn : ℝ) / qd < ((φ : ℝ) + 1) / 2 ^ (t + 1) := by
    rw [div_lt_div_iff₀ hqd hD]; linarith
  have e2 : ((φ : ℝ) - 5) / 2 ^ (t + 1) < (qn : ℝ) / qd := by
    rw [div_lt_div_iff₀ hD hqd]; linarith
  rw [abs_lt] at hφ
  set u : ℝ := 1 / 2 ^ t with hu
  have hDu : (1 : ℝ) / 2 ^ (t + 1) = u / 2 := by rw [hu, pow_succ]; field_simp
  have ha : ((φ : ℝ) + 1) / 2 ^ (t + 1) = φ / 2 ^ (t + 1) + 1 / 2 ^ (t + 1) := by ring
  have hb : ((φ : ℝ) - 5) / 2 ^ (t + 1) = φ / 2 ^ (t + 1) - 5 * (1 / 2 ^ (t + 1)) := by ring
  have h3 : (3 : ℝ) / 2 ^ t = 3 * u := by rw [hu]; ring
  have h2t : (2 : ℝ) / 2 ^ t = 2 * u := by rw [hu]; ring
  rw [ha, hDu] at e1; rw [hb, hDu] at e2; rw [hDu] at hφ; rw [h2t] at hQ2; rw [h3]
  constructor <;> linarith [hφ.1, hφ.2]


section Rec
variable (w : ℕ) (O : OracleAccess) (ω : ℕ → Bool)

lemma radv_qHi (c : Config RecState) (h1 : c.st.pc = .est) (h2 : c.st.est.pc = .qHi) :
    ((recycle w).advance O w ω c).st =
      { c.st with est := { c.st.est with aHi := O.φ c.st.est.x (c.st.est.j + 1), pc := .qLo } } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  simp [Machine.advance, recycle, recStep, h1, estStep, h2, Action.lift, Charged.mapVal, Config.apply]

lemma radv_qLo0 (c : Config RecState) (h1 : c.st.pc = .est) (h2 : c.st.est.pc = .qLo)
    (h3 : c.st.est.x = 0) :
    ((recycle w).advance O w ω c).st =
      { c.st with est := { c.st.est with aLo := 0, pc := .test } } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  simp [Machine.advance, recycle, recStep, h1, estStep, h2, h3, Action.lift, Charged.mapVal, Config.apply]

lemma radv_qLo1 (c : Config RecState) (h1 : c.st.pc = .est) (h2 : c.st.est.pc = .qLo)
    (h3 : c.st.est.x ≠ 0) :
    ((recycle w).advance O w ω c).st =
      { c.st with est := { c.st.est with aLo := O.φ (c.st.est.x - 1) (c.st.est.j + 1), pc := .test } } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  simp [Machine.advance, recycle, recStep, h1, estStep, h2, h3, Action.lift, Charged.mapVal, Config.apply]

lemma radv_test (c : Config RecState) (h1 : c.st.pc = .est) (h2 : c.st.est.pc = .test) :
    ((recycle w).advance O w ω c).st =
      { c.st with est := if 4 * (c.st.est.ν : ℤ) ≤ c.st.est.aHi - c.st.est.aLo - 2 then
          { c.st.est with u := c.st.est.aHi - c.st.est.aLo - 2, pc := .done }
          else { c.st.est with j := c.st.est.j + 1, pc := .qHi } } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  by_cases h : 4 * (c.st.est.ν : ℤ) ≤ c.st.est.aHi - c.st.est.aLo - 2
  · simp [Machine.advance, recycle, recStep, h1, estStep, h2, Action.lift, Charged.mapVal, Config.apply,
      subZ, mulZ, leZ, bigOp, h]
  · simp [Machine.advance, recycle, recStep, h1, estStep, h2, Action.lift, Charged.mapVal, Config.apply,
      subZ, mulZ, leZ, bigOp, h]

lemma radv_estdone (c : Config RecState) (h1 : c.st.pc = .est) (h2 : c.st.est.pc = .done) :
    ((recycle w).advance O w ω c).st = { c.st with pc := .setS } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  simp [Machine.advance, recycle, recStep, h1, estStep, h2, Config.apply]

lemma radv_setS (c : Config RecState) (h1 : c.st.pc = .setS) :
    ((recycle w).advance O w ω c).st = { c.st with
      sv := ((ceilLog2Ratio w ((c.st.Δ : ℤ) * 2 ^ (c.st.est.j + 1)) ((c.st.M : ℤ) * c.st.est.u)).val - 2).toNat,
      κ := ((ceilLog2Ratio w ((c.st.Δ : ℤ) * 2 ^ (c.st.est.j + 1)) ((c.st.M : ℤ) * c.st.est.u)).val - 2).toNat
        + ((ceilLog2Ratio w (c.st.M : ℤ) 1).val).toNat,
      pc := .read } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  simp [Machine.advance, recycle, recStep, h1, Config.apply, shlZ, mulZ, bigOp]

lemma radv_read1 (c : Config RecState) (h1 : c.st.pc = .read) (h2 : c.st.r < c.st.sv) :
    ((recycle w).advance O w ω c).st = { c.st with
      bs := ((c.st.bs : ℤ) * 2 ^ (c.st.sv - c.st.r) + (bitsValue ω c.pos (c.st.sv - c.st.r) : ℤ)).toNat,
      pc := .qLo } ∧
    ((recycle w).advance O w ω c).pos = c.pos + (c.st.sv - c.st.r) := by
  simp [Machine.advance, recycle, recStep, h1, h2, Config.apply, shlZ, addZ, bigOp]

lemma radv_read0 (c : Config RecState) (h1 : c.st.pc = .read) (h2 : ¬ c.st.r < c.st.sv) :
    ((recycle w).advance O w ω c).st = { c.st with pc := .qLo } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  simp [Machine.advance, recycle, recStep, h1, h2, Config.apply]

lemma radv_qLo (c : Config RecState) (h1 : c.st.pc = .qLo) :
    ((recycle w).advance O w ω c).st = { c.st with
      aLo := (if c.st.X = 0 then 0 else O.φ (c.st.X - 1) (c.st.κ + 1)), pc := .qHi } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  by_cases h : c.st.X = 0
  · simp [Machine.advance, recycle, recStep, h1, h, Config.apply]
  · simp [Machine.advance, recycle, recStep, h1, h, Config.apply]

lemma radv_qHi' (c : Config RecState) (h1 : c.st.pc = .qHi) :
    ((recycle w).advance O w ω c).st = { c.st with aHi := O.φ c.st.X (c.st.κ + 1), pc := .final } ∧
    ((recycle w).advance O w ω c).pos = c.pos := by
  simp [Machine.advance, recycle, recStep, h1, Config.apply]

lemma radv_final (c : Config RecState) (h1 : c.st.pc = .final) :
    let s' := ((recycle w).advance O w ω c).st
    s'.pc = .done ∧ s'.Z = c.st.Z ∧ s'.M = c.st.M ∧ s'.Δ = c.st.Δ ∧ s'.X = c.st.X ∧ s'.r = c.st.r ∧
    s'.bs = c.st.bs ∧ s'.est = c.st.est ∧ s'.sv = c.st.sv ∧ s'.κ = c.st.κ ∧ s'.aLo = c.st.aLo ∧
    s'.aHi = c.st.aHi ∧
    s'.Um = -(Int.fdiv (-(((c.st.M : ℤ) * 2 ^ c.st.sv) * (c.st.aLo + 1))) (2 ^ (c.st.κ + 1))) ∧
    s'.Up = Int.fdiv (((c.st.M : ℤ) * 2 ^ c.st.sv) * (c.st.aHi - 1)) (2 ^ (c.st.κ + 1)) ∧
    s'.V = (c.st.Z : ℤ) * 2 ^ c.st.sv +
      (if c.st.r ≤ c.st.sv then (c.st.bs : ℤ) else Int.fdiv (c.st.bs : ℤ) (2 ^ (c.st.r - c.st.sv))) := by
  intro s'
  have key : ∀ (b1 b2 : Bool), True := fun _ _ => trivial
  by_cases hr : c.st.r ≤ c.st.sv
  · simp only [s', Machine.advance, recycle, recStep, h1, Config.apply, bind_val, pure_val, pow2, shlZ,
      addZ, mulZ, cdivZ, subZ, fdivZ, leZ, ltZ, bigOp, hr, ↓reduceIte]
    split_ifs <;> simp
  · simp only [s', Machine.advance, recycle, recStep, h1, Config.apply, bind_val, pure_val, pow2, shlZ,
      addZ, mulZ, cdivZ, subZ, fdivZ, leZ, ltZ, shrZ, bigOp, hr, ↓reduceIte]
    split_ifs <;> simp

lemma radv_done (c : Config RecState) (h1 : c.st.pc = .done) :
    (recycle w).advance O w ω c = c := by
  simp [Machine.advance, recycle, recStep, h1]

lemma recStep_halt (s : RecState) (h : (recStep w s).isHalt = true) : s.pc = .done := by
  rcases hp : s.pc with _ | _ | _ | _ | _ | _ | _
  · rcases he : s.est.pc with _ | _ | _ | _
    all_goals first
      | (by_cases hx : s.est.x = 0 <;> simp [recStep, hp, estStep, he, hx, Action.isHalt, Action.lift] at h)
      | (simp [recStep, hp, estStep, he, Action.isHalt, Action.lift] at h)
  · simp [recStep, hp, Action.isHalt] at h
  · by_cases hr : s.r < s.sv <;> simp [recStep, hp, hr, Action.isHalt] at h
  · by_cases hx : s.X = 0 <;> simp [recStep, hp, hx, Action.isHalt] at h
  · simp [recStep, hp, Action.isHalt] at h
  · simp [recStep, hp, Action.isHalt] at h
  · rfl

end Rec

section R2

open Classical in
lemma run_inv {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (s : σ)
    (P : Config σ → Prop) (h0 : P (Config.init A s)) (hs : ∀ c, P c → P (A.advance O w ω c))
    (c : Config σ) (hc : A.run O w ω s = some c) : P c ∧ (A.step c.st).isHalt = true := by
  have key : ∀ n, P (A.iter O w ω s n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [iter_succ']; exact hs _ ih
  unfold Machine.run at hc
  split_ifs at hc with hH
  cases hc
  exact ⟨key _, Nat.find_spec hH⟩

def lowAns (O : OracleAccess) (X k : ℕ) : ℤ := if X = 0 then 0 else O.φ (X - 1) k

def EI (O : OracleAccess) (X : ℕ) (e : EstState) : Prop :=
  e.x = X ∧ e.ν = 1 ∧
  (e.pc = .qLo → e.aHi = O.φ X (e.j + 1)) ∧
  (e.pc = .test → e.aHi = O.φ X (e.j + 1) ∧ e.aLo = lowAns O X (e.j + 1)) ∧
  (e.pc = .done → e.aHi = O.φ X (e.j + 1) ∧ e.aLo = lowAns O X (e.j + 1) ∧
    e.u = e.aHi - e.aLo - 2 ∧ 4 ≤ e.u)

def SV (w : ℕ) (s : RecState) : Prop :=
  s.sv = ((ceilLog2Ratio w ((s.Δ : ℤ) * 2 ^ (s.est.j + 1)) ((s.M : ℤ) * s.est.u)).val - 2).toNat ∧
  s.κ = s.sv + ((ceilLog2Ratio w (s.M : ℤ) 1).val).toNat

def BI (ω' : ℕ → Bool) (bs0 : ℕ) (s : RecState) (pos : ℕ) : Prop :=
  pos = s.sv - s.r ∧ (s.bs : ℤ) = (if s.r < s.sv then (bs0 : ℤ) * 2 ^ (s.sv - s.r) +
    (bitsValue ω' 0 (s.sv - s.r) : ℤ) else bs0)

def RI (w : ℕ) (O : OracleAccess) (ω' : ℕ → Bool) (Z M Δ X r bs0 : ℕ) (c : Config RecState) : Prop :=
  c.st.Z = Z ∧ c.st.M = M ∧ c.st.Δ = Δ ∧ c.st.X = X ∧ c.st.r = r ∧ EI O X c.st.est ∧
  (c.st.pc = .est → c.pos = 0 ∧ c.st.bs = bs0) ∧
  (c.st.pc ≠ .est → c.st.est.pc = .done) ∧
  (c.st.pc = .setS → c.pos = 0 ∧ c.st.bs = bs0) ∧
  (c.st.pc = .read → SV w c.st ∧ c.pos = 0 ∧ c.st.bs = bs0) ∧
  ((c.st.pc = .qLo ∨ c.st.pc = .qHi ∨ c.st.pc = .final ∨ c.st.pc = .done) →
    SV w c.st ∧ BI ω' bs0 c.st c.pos) ∧
  ((c.st.pc = .qHi ∨ c.st.pc = .final ∨ c.st.pc = .done) → c.st.aLo = lowAns O X (c.st.κ + 1)) ∧
  ((c.st.pc = .final ∨ c.st.pc = .done) → c.st.aHi = O.φ X (c.st.κ + 1)) ∧
  (c.st.pc = .done →
    c.st.Um = -(Int.fdiv (-(((M : ℤ) * 2 ^ c.st.sv) * (c.st.aLo + 1))) (2 ^ (c.st.κ + 1))) ∧
    c.st.Up = Int.fdiv (((M : ℤ) * 2 ^ c.st.sv) * (c.st.aHi - 1)) (2 ^ (c.st.κ + 1)) ∧
    c.st.V = (Z : ℤ) * 2 ^ c.st.sv +
      (if r ≤ c.st.sv then (c.st.bs : ℤ) else Int.fdiv (c.st.bs : ℤ) (2 ^ (r - c.st.sv))))

lemma RI_init (w : ℕ) (O : OracleAccess) (ω' : ℕ → Bool) (Z M Δ X r bs0 : ℕ) :
    RI w O ω' Z M Δ X r bs0 (Config.init (recycle w) (RecState.init Z M Δ X r bs0)) := by
  simp [RI, EI, Config.init, RecState.init, EstState.init]

lemma RI_step (w : ℕ) (O : OracleAccess) (ω' : ℕ → Bool) (Z M Δ X r bs0 : ℕ) (c : Config RecState)
    (h : RI w O ω' Z M Δ X r bs0 c) :
    RI w O ω' Z M Δ X r bs0 ((recycle w).advance O w ω' c) := by
  obtain ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, he1, he2, he3⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rcases hp : c.st.pc with _ | _ | _ | _ | _ | _ | _
  · obtain ⟨hpos, hbs⟩ := h1 hp
    rcases hq : c.st.est.pc with _ | _ | _ | _
    · obtain ⟨hst, hps⟩ := radv_qHi w O ω' c hp hq
      unfold RI EI; rw [hst, hps]
      refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, fun _ => by simp [hex], by simp, by simp⟩,
        fun _ => ⟨hpos, hbs⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp]
    · by_cases hx0 : c.st.est.x = 0
      · obtain ⟨hst, hps⟩ := radv_qLo0 w O ω' c hp hq hx0
        unfold RI EI; rw [hst, hps]
        refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, by simp, fun _ => ⟨he1 hq, ?_⟩, by simp⟩,
          fun _ => ⟨hpos, hbs⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp, lowAns, ← hex, hx0]
      · obtain ⟨hst, hps⟩ := radv_qLo1 w O ω' c hp hq hx0
        unfold RI EI; rw [hst, hps]
        refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, by simp, fun _ => ⟨he1 hq, ?_⟩, by simp⟩,
          fun _ => ⟨hpos, hbs⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp, lowAns, ← hex, hx0]
    · obtain ⟨hst, hps⟩ := radv_test w O ω' c hp hq
      obtain ⟨hah, hal⟩ := he2 hq
      unfold RI EI; rw [hst, hps]
      by_cases hc : 4 * (c.st.est.ν : ℤ) ≤ c.st.est.aHi - c.st.est.aLo - 2
      · simp only [hc, ↓reduceIte]
        refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, by simp, by simp, fun _ => ⟨hah, hal, by first | rfl | trivial, ?_⟩⟩,
          fun _ => ⟨hpos, hbs⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
      · simp only [hc, ↓reduceIte]
        refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, by simp, by simp, by simp⟩,
          fun _ => ⟨hpos, hbs⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp]
    · obtain ⟨hst, hps⟩ := radv_estdone w O ω' c hp hq
      unfold RI EI; rw [hst, hps]
      refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, he1, he2, he3⟩, by simp, fun _ => hq,
        fun _ => ⟨hpos, hbs⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · obtain ⟨hpos, hbs⟩ := h3 hp
    obtain ⟨hst, hps⟩ := radv_setS w O ω' c hp
    have hd := h2 (by simp [hp])
    unfold RI EI; rw [hst, hps]
    refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, he1, he2, he3⟩, by simp, fun _ => hd, by simp,
      fun _ => ⟨⟨by first | rfl | trivial, by first | rfl | trivial⟩, hpos, hbs⟩, ?_, ?_, ?_, ?_⟩ <;> simp
  · obtain ⟨hsv, hpos, hbs⟩ := h4 hp
    have hd := h2 (by simp [hp])
    by_cases hrs : c.st.r < c.st.sv
    · obtain ⟨hst, hps⟩ := radv_read1 w O ω' c hp hrs
      unfold RI EI; rw [hst, hps]
      refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, he1, he2, he3⟩, by simp, fun _ => hd, by simp, by simp,
        fun _ => ⟨hsv, ?_, ?_⟩, by simp, by simp, by simp⟩
      · simp [hpos]
      · simp only [hrs, ↓reduceIte, hpos, hbs]
        rw [Int.toNat_of_nonneg (by positivity)]
    · obtain ⟨hst, hps⟩ := radv_read0 w O ω' c hp hrs
      unfold RI EI; rw [hst, hps]
      refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, he1, he2, he3⟩, by simp, fun _ => hd, by simp, by simp,
        fun _ => ⟨hsv, ?_, ?_⟩, by simp, by simp, by simp⟩
      · simp only; omega
      · simp [hrs, hbs]
  · obtain ⟨hsv, hbi⟩ := h5 (by simp [hp])
    have hd := h2 (by simp [hp])
    obtain ⟨hst, hps⟩ := radv_qLo w O ω' c hp
    unfold RI EI; rw [hst, hps]
    refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, he1, he2, he3⟩, by simp, fun _ => hd, by simp, by simp,
      fun _ => ⟨hsv, hbi⟩, fun _ => ?_, by simp, by simp⟩
    simp [lowAns, hX]
  · obtain ⟨hsv, hbi⟩ := h5 (by simp [hp])
    have hd := h2 (by simp [hp])
    have hlo := h6 (by simp [hp])
    obtain ⟨hst, hps⟩ := radv_qHi' w O ω' c hp
    unfold RI EI; rw [hst, hps]
    refine ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, he1, he2, he3⟩, by simp, fun _ => hd, by simp, by simp,
      fun _ => ⟨hsv, hbi⟩, fun _ => hlo, fun _ => ?_, by simp⟩
    simp [hX]
  · obtain ⟨hsv, hbi⟩ := h5 (by simp [hp])
    have hd := h2 (by simp [hp])
    have hlo := h6 (by simp [hp])
    have hhi := h7 (by simp [hp])
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩ := radv_final w O ω' c hp
    set c' := (recycle w).advance O w ω' c
    have hsv' : SV w c'.st := by unfold SV; rw [q4, q3, q8, q9, q10]; exact hsv
    have hbi' : BI ω' bs0 c'.st c'.pos := by
      have hp' : c'.pos = c.pos := by simp [c', Machine.advance, recycle, recStep, hp, Config.apply]
      unfold BI; rw [hp', q6, q7, q9]; exact hbi
    refine ⟨q2.trans hZ, q3.trans hM, q4.trans hΔ, q5.trans hX, q6.trans hr, by rw [q8]; exact ⟨hex, hen, he1, he2, he3⟩,
      fun h => by simp [q1] at h, fun _ => by rw [q8]; exact hd, fun h => by simp [q1] at h,
      fun h => by simp [q1] at h, fun _ => ⟨hsv', hbi'⟩, fun _ => by rw [q11, q10]; exact hlo,
      fun _ => by rw [q12, q10]; exact hhi, fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [q13, q9, q10, q11, hM]
    · rw [q14, q9, q10, q12, hM]
    · rw [q15, q9, hZ, hr, q7]
  · rw [radv_done w O ω' c hp]
    exact ⟨hZ, hM, hΔ, hX, hr, ⟨hex, hen, he1, he2, he3⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩

def ISI (ω : ℕ → Bool) (z M : ℕ) (c : Config ISState) : Prop :=
  c.pos = c.st.r ∧ c.st.bs = bitsValue ω 0 c.st.r ∧ c.st.Z = z ∧ c.st.M = M

lemma ISI_step (w : ℕ) (O : OracleAccess) (ω : ℕ → Bool) (z M : ℕ) (c : Config ISState)
    (h : ISI ω z M c) : ISI ω z M ((intervalSample w).advance O w ω c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases hp : c.st.pc with _ | _ | _ | _ | _
  · obtain ⟨-, -, -, -, -, -, e1, e2, e3, e4, e5⟩ := adv_head w O ω c hp
    exact ⟨by rw [e5, e1, h1], by rw [e2, e1, h2], by rw [e3, h3], by rw [e4, h4]⟩
  · rw [adv_ask w O ω c hp]; exact ⟨by simp [Config.apply, h1], h2, h3, h4⟩
  · obtain ⟨-, e1, e2, e3, e4, e5, -⟩ := adv_decide w O ω c hp
    exact ⟨by rw [e5, e1, h1], by rw [e2, e1, h2], by rw [e3, h3], by rw [e4, h4]⟩
  · obtain ⟨-, -, e1, e2, e3, e4, e5, -⟩ := adv_bit w O ω c hp
    refine ⟨by rw [e5, e1, h1], ?_, by rw [e3, h3], by rw [e4, h4]⟩
    rw [e2, e1, bv_succ, h2, h1]
  · rw [adv_done w O ω c hp]; exact ⟨h1, h2, h3, h4⟩

end R2


lemma close_inv (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M z : ℕ) (hM : 1 ≤ M) (hz : z < M)
    (ω : ℕ → Bool) (n : ℕ) :
    ∀ j, j < ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) n).st.t →
      ∃ y : ℕ, O.F y - 3 / 2 ^ j < Qvar M z ω ∧ Qvar M z ω < O.F y + 3 / 2 ^ j := by
  induction n with
  | zero => intro j hj; simp [Machine.iter, Config.init, ISState.init] at hj
  | succ n ih =>
    intro j hj
    rcases t_succ_le w O.toOracleAccess ω z M n with ht | ⟨hpc, ht, h1, h2⟩
    · exact ih j (ht ▸ hj)
    rcases Nat.lt_succ_iff_lt_or_eq.1 (ht ▸ hj) with hj' | rfl
    · exact ih j hj'
    -- the decide state at n
    obtain _ | m := n
    · simp [Machine.iter, Config.init, ISState.init] at hpc
    obtain ⟨hpa, hta, hqna, hqda, hmid, hans⟩ := pred_decide w O.toOracleAccess ω z M m hpc
    obtain _ | m' := m
    · simp [Machine.iter, Config.init, ISState.init] at hpa
    obtain ⟨hph, htb, hqnb, hqdb⟩ := pred_ask w O.toOracleAccess ω z M m' hpa
    have h51 := proposition_5_1 w O hO M z hM hz ω m' hph
    refine ⟨((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) (m' + 1 + 1)).st.mid, ?_⟩
    set S := ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) (m' + 1 + 1)).st
    have hφ := hO.approx_err S.mid (S.t + 1)
    rw [hans] at h1 h2
    rw [← hta, ← hmid] at h1 h2
    have := undecided_close (O.F S.mid) (O.φ S.mid (S.t + 1)) S.t S.qn S.qd (Qvar M z ω) ?_ h1 h2 ?_ ?_
    · exact this
    · simpa [CDFOracle.approx] using hφ
    · have := h51.2.1; rw [ISState.qhat] at this; rw [hqda, hqdb, hqna, hqnb]; exact this
    · have := h51.2.2.1; rw [ISState.qhat] at this; rw [hqda, hqdb, hqna, hqnb, hta, htb]; exact this

instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel] <;> norm_num

instance coin_prob : IsProbabilityMeasure coinMeasure := by unfold coinMeasure; infer_instance

end F8

open Classical F8 in
theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M : ℕ) (hM : 1 ≤ M) (x : ℕ)
    (hx : 0 < pmf O.F x) (k : ℕ) :
    stepMeasure M {p | ∃ c : Config ISState, intervalSampleOn w O.toOracleAccess M p = some c ∧
        c.st.lo = x ∧ k < c.st.t} ≤
      ENNReal.ofReal (6 / (2 ^ k * pmf O.F x)) * stepMeasure M (isEvent w O.toOracleAccess M x) := by
  set a : ℝ := 3 / 2 ^ k with ha
  set U : Set ℝ := Set.Ico (cdfPrev O.F x) (cdfPrev O.F x + a) ∪ Set.Ioc (O.F x - a) (O.F x) with hU
  have hUm : MeasurableSet U := measurableSet_Ico.union measurableSet_Ioc
  have hsub : {p : ℕ × (ℕ → Bool) | ∃ c : Config ISState, intervalSampleOn w O.toOracleAccess M p = some c ∧
        c.st.lo = x ∧ k < c.st.t} ⊆ {p | ¬ p.1 < M} ∪
        {p | p ∈ isEvent w O.toOracleAccess M x ∧ Qvar M p.1 p.2 ∈ U} := by
    rintro ⟨z, ω⟩ ⟨c, hc, hlo, hk⟩
    by_cases hz : z < M
    swap; · exact Or.inl hz
    refine Or.inr ⟨⟨c, hc, hlo⟩, ?_⟩
    simp only [intervalSampleOn, Machine.run] at hc
    split_ifs at hc with hH
    cases hc
    set N := Nat.find hH with hN
    have hHN : (intervalSample w).HaltsBy O.toOracleAccess w ω (ISState.init z M) N := Nat.find_spec hH
    have hdone := isStep_halt w _ hHN
    obtain _ | N' := N
    · simp [Machine.iter, Config.init, ISState.init] at hdone
    have hnd : ((intervalSample w).iter O.toOracleAccess w ω (ISState.init z M) N').st.pc ≠ .done := by
      intro hd
      have : N' < Nat.find hH := by omega
      refine Nat.find_min hH this ?_
      show (isStep w _).isHalt = true
      simp [isStep, hd, Action.isHalt]
    obtain ⟨hph, hlo', hh, hhi, hhle⟩ := pred_done w O.toOracleAccess ω z M N' hdone hnd
    have h51 := proposition_5_1 w O hO M z hM hz ω N' hph
    rw [hhi] at h51
    have hQlo : cdfPrev O.F x ≤ Qvar M z ω := by rw [← hlo, hlo']; exact h51.2.2.2.1
    have hQhi : Qvar M z ω ≤ O.F x := by
      refine h51.2.2.2.2.trans (hO.cdf.mono ?_); rw [← hlo, hlo']; exact hhle
    obtain ⟨y, hy1, hy2⟩ := close_inv w O hO M z hM hz ω (N' + 1) k hk
    simp only [Set.mem_setOf_eq]
    rcases le_or_gt x y with hxy | hxy
    · right; refine ⟨?_, hQhi⟩; have := hO.cdf.mono hxy; linarith
    · left; refine ⟨hQlo, ?_⟩
      have hx1 : cdfPrev O.F x = O.F (x - 1) := by simp [cdfPrev]; omega
      have := hO.cdf.mono (show y ≤ x - 1 by omega)
      rw [hx1] at hQlo ⊢; linarith
  have h0 : stepMeasure M {p : ℕ × (ℕ → Bool) | ¬ p.1 < M} = 0 := by
    have e : {p : ℕ × (ℕ → Bool) | ¬ p.1 < M} = {z : ℕ | ¬ z < M} ×ˢ Set.univ := by ext; simp
    have hu : uniformNat M {z : ℕ | ¬ z < M} = 0 := by
      simp only [uniformNat, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
        Measure.dirac_apply]
      rw [Finset.sum_eq_zero]
      · simp
      · intro z hz
        simp only [Finset.mem_range] at hz
        simp [Set.indicator, hz]
    rw [e, stepMeasure, Measure.prod_prod, hu, zero_mul]
  have h53 := proposition_5_3 w O hO M hM
  have hapos : 0 < a := by rw [ha]; positivity
  calc _ ≤ stepMeasure M ({p | ¬ p.1 < M} ∪ {p | p ∈ isEvent w O.toOracleAccess M x ∧ Qvar M p.1 p.2 ∈ U}) :=
        measure_mono hsub
    _ ≤ stepMeasure M {p | ¬ p.1 < M} + stepMeasure M {p | p ∈ isEvent w O.toOracleAccess M x ∧ Qvar M p.1 p.2 ∈ U} :=
        measure_union_le _ _
    _ = volume (U ∩ Set.Icc (cdfPrev O.F x) (O.F x)) := by rw [h0, zero_add, h53.2.2 x hx U hUm]
    _ ≤ volume U := measure_mono Set.inter_subset_left
    _ ≤ volume (Set.Ico (cdfPrev O.F x) (cdfPrev O.F x + a)) + volume (Set.Ioc (O.F x - a) (O.F x)) :=
        measure_union_le _ _
    _ = ENNReal.ofReal (6 / (2 ^ k * pmf O.F x)) * stepMeasure M (isEvent w O.toOracleAccess M x) := by
        rw [h53.2.1 x, Real.volume_Ico, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        have hpm : pmf O.F x ≠ 0 := hx.ne'
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hpm, ha]; ring
