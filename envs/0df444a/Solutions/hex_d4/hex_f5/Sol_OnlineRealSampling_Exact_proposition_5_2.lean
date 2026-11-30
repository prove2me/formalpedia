-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:51:54.662052+00:00
-- url     : https://prove2.me/submissions/483f91b4-1b59-4fb5-8c94-2230370bb568

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms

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

end F8


namespace F8A

lemma fdiv_bounds (n K : ℤ) (hK : 0 < K) :
    ((Int.fdiv n K : ℤ) : ℝ) ≤ (n : ℝ) / K ∧ (n : ℝ) / K < (Int.fdiv n K : ℝ) + 1 := by
  rw [Int.fdiv_eq_ediv_of_nonneg n hK.le]
  have h1 := Int.ediv_mul_le n hK.ne'
  have h2 := Int.lt_ediv_add_one_mul_self n hK
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  constructor
  · rw [le_div_iff₀ hKr]; exact_mod_cast h1
  · rw [div_lt_iff₀ hKr]; exact_mod_cast h2

lemma est_bounds (FX cP : ℝ) (aH aL : ℤ) (ψ : ℝ) (hψ : 0 < ψ)
    (h1 : |FX - aH / ψ| < 1 / ψ) (h2 : |cP - aL / ψ| < 1 / ψ)
    (hu : (4:ℤ) ≤ aH - aL - 2) :
    ((aH - aL - 2 : ℤ) : ℝ) / ψ < FX - cP ∧ FX - cP < 2 * (((aH - aL - 2 : ℤ) : ℝ) / ψ) := by
  rw [abs_lt] at h1 h2
  have hu' : (4:ℝ) ≤ ((aH - aL - 2 : ℤ) : ℝ) := by exact_mod_cast hu
  have hi : (0:ℝ) ≤ ψ⁻¹ := inv_nonneg.2 hψ.le
  have hm := mul_le_mul_of_nonneg_right hu' hi
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  simp only [div_eq_mul_inv, one_mul] at *
  push_cast at *
  constructor <;> nlinarith

lemma sv_bounds (Δ M u ψ f : ℝ) (e : ℤ) (hM : 1 ≤ M) (hMΔ : M ≤ Δ) (hψ : 0 < ψ)
    (hf1 : u / ψ < f) (hf2 : f < 2 * (u / ψ)) (hf3 : f ≤ 1)
    (he1 : Δ * ψ ≤ M * u * 2 ^ e) (he2 : M * u * 2 ^ (e - 1) < Δ * ψ) :
    Δ / 4 ≤ 2 ^ (e - 2).toNat * M * f ∧ 2 ^ (e - 2).toNat * M * f ≤ Δ := by
  have hMp : (0:ℝ) < M := by linarith
  have hMf1 : M * (u / ψ) < M * f := mul_lt_mul_of_pos_left hf1 hMp
  have hMf2 : M * f < M * (2 * (u / ψ)) := mul_lt_mul_of_pos_left hf2 hMp
  have hE : (0:ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have hz1 : ((2:ℝ) ^ (e - 1)) = 2 ^ e / 2 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  rw [hz1] at he2
  have k1 : Δ ≤ M * (u / ψ) * 2 ^ e := by
    rw [show M * (u / ψ) * 2 ^ e = (M * u * 2 ^ e) / ψ by ring, le_div_iff₀ hψ]; exact he1
  have k2 : M * (u / ψ) * 2 ^ e < 2 * Δ := by
    rw [show M * (u / ψ) * 2 ^ e = (M * u * 2 ^ e) / ψ by ring, div_lt_iff₀ hψ]; linarith
  rcases le_or_gt 2 e with he | he
  · have hz : ((2:ℝ) ^ (e - 2).toNat) = 2 ^ e / 4 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ (by norm_num)]; norm_num
    rw [hz]
    have a1 := mul_lt_mul_of_pos_left hMf1 (show (0:ℝ) < 2 ^ e / 4 by positivity)
    have a2 := mul_lt_mul_of_pos_left hMf2 (show (0:ℝ) < 2 ^ e / 4 by positivity)
    constructor
    · nlinarith
    · nlinarith
  · have hz : (e - 2).toNat = 0 := by omega
    rw [hz, pow_zero, one_mul]
    have h2e : (2:ℝ) ^ e ≤ 2 := by
      calc (2:ℝ) ^ e ≤ 2 ^ (1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2 := by norm_num
    have hMu : 0 ≤ M * (u / ψ) := by
      have : 0 < f := by
        by_contra hneg
        push Not at hneg
        nlinarith
      nlinarith
    constructor
    · nlinarith
    · nlinarith

/-- Upper threshold. `s = M 2^sv`, `K = 2^(κ+1)`, with `2 s ≤ K`. -/
lemma up_bounds (FX s K : ℝ) (aH : ℤ) (Up : ℤ) (hs : 0 ≤ s) (hK : 0 < K) (hsK : 2 * s ≤ K)
    (h1 : |FX - aH / K| < 1 / K)
    (hUp1 : (Up : ℝ) ≤ s * (aH - 1) / K) (hUp2 : s * (aH - 1) / K < Up + 1) :
    s * FX - 2 ≤ Up ∧ (Up : ℝ) ≤ s * FX := by
  rw [abs_lt] at h1
  obtain ⟨h1a, h1b⟩ := h1
  have e1 : ((aH : ℝ) - 1) / K < FX := by
    have : ((aH : ℝ) - 1) / K = aH / K - 1 / K := by ring
    linarith
  have e2 : FX - 2 / K < ((aH : ℝ) - 1) / K := by
    have : ((aH : ℝ) - 1) / K = aH / K - 1 / K := by ring
    have : 2 / K = 1 / K + 1 / K := by ring
    linarith
  have m1 := mul_le_mul_of_nonneg_left e1.le hs
  have m2 := mul_le_mul_of_nonneg_left e2.le hs
  have q : s * (2 / K) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hK]; linarith
  rw [mul_div_assoc] at hUp1 hUp2
  constructor
  · rw [mul_sub] at m2; linarith
  · linarith

lemma um_bounds (cP s K : ℝ) (aL : ℤ) (Um : ℤ) (hs : 0 ≤ s) (hK : 0 < K) (hsK : 2 * s ≤ K)
    (h1 : |cP - aL / K| < 1 / K)
    (hUm1 : s * (aL + 1) / K ≤ Um) (hUm2 : (Um : ℝ) < s * (aL + 1) / K + 1) :
    s * cP ≤ Um ∧ (Um : ℝ) ≤ s * cP + 2 := by
  rw [abs_lt] at h1
  obtain ⟨h1a, h1b⟩ := h1
  have e1 : cP < ((aL : ℝ) + 1) / K := by
    have : ((aL : ℝ) + 1) / K = aL / K + 1 / K := by ring
    linarith
  have e2 : ((aL : ℝ) + 1) / K < cP + 2 / K := by
    have : ((aL : ℝ) + 1) / K = aL / K + 1 / K := by ring
    have : 2 / K = 1 / K + 1 / K := by ring
    linarith
  have m1 := mul_le_mul_of_nonneg_left e1.le hs
  have m2 := mul_le_mul_of_nonneg_left e2.le hs
  have q : s * (2 / K) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hK]; linarith
  rw [mul_div_assoc] at hUm1 hUm2
  constructor
  · linarith
  · rw [mul_add] at m2; linarith

lemma cdf_le_one (O : CDFOracle) (hO : O.Valid) (x : ℕ) : O.F x ≤ 1 :=
  hO.cdf.mono.ge_of_tendsto hO.cdf.tendsto_one x

lemma cdfPrev_nonneg (O : CDFOracle) (hO : O.Valid) (x : ℕ) : 0 ≤ cdfPrev O.F x := by
  unfold cdfPrev
  split_ifs
  · rfl
  · exact hO.cdf.nonneg_zero.trans (hO.cdf.mono (Nat.zero_le _))

end F8A

namespace F8A

lemma hi_err (O : CDFOracle) (hO : O.Valid) (X k : ℕ) :
    |O.F X - (O.φ X k : ℝ) / 2 ^ k| < 1 / 2 ^ k := by
  simpa [CDFOracle.approx] using hO.approx_err X k

lemma low_err (O : CDFOracle) (hO : O.Valid) (X k : ℕ) :
    |cdfPrev O.F X - (F8.lowAns O.toOracleAccess X k : ℝ) / 2 ^ k| < 1 / 2 ^ k := by
  unfold F8.lowAns cdfPrev
  split_ifs with h
  · simp
  · simpa [CDFOracle.approx] using hO.approx_err (X - 1) k

end F8A

theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ z : ℕ) (hM : 1 ≤ M)
    (hMΔ : M ≤ Δ) (hz : z < M) (ω : ℕ → Bool) (out : SampleOut)
    (hout : sampleRun w O.toOracleAccess z M Δ ω = some out) :
    (Δ : ℝ) / 4 ≤ 2 ^ out.sv * M * pmf O.F out.X ∧ 2 ^ out.sv * M * pmf O.F out.X ≤ Δ ∧
      2 ^ out.sv * M * O.F out.X - 2 ≤ out.Up ∧ (out.Up : ℝ) ≤ 2 ^ out.sv * M * O.F out.X ∧
      2 ^ out.sv * M * cdfPrev O.F out.X ≤ out.Um ∧
        (out.Um : ℝ) ≤ 2 ^ out.sv * M * cdfPrev O.F out.X + 2 ∧
      (out.V : ℝ) ≤ 2 ^ out.sv * M * Qvar M z ω ∧ 2 ^ out.sv * M * Qvar M z ω ≤ out.V + 1 := by
  unfold sampleRun at hout
  rcases h1 : (intervalSample w).run O.toOracleAccess w ω (ISState.init z M) with _ | c1
  · simp [h1] at hout
  simp only [h1] at hout
  rcases h2 : (recycle w).run O.toOracleAccess w (fun j => ω (c1.pos + j))
      (RecState.init z M Δ c1.st.lo c1.st.r c1.st.bs) with _ | c2
  · simp [h2] at hout
  simp only [h2, Option.some.injEq] at hout
  subst hout
  obtain ⟨⟨hpos1, hbs1, hZ1, hM1⟩, -⟩ := F8.run_inv (intervalSample w) O.toOracleAccess w ω _
    (F8.ISI ω z M) (by simp [F8.ISI, Config.init, ISState.init, bitsValue])
    (F8.ISI_step w O.toOracleAccess ω z M) c1 h1
  obtain ⟨hRI, hhalt⟩ := F8.run_inv (recycle w) O.toOracleAccess w _ _
    (F8.RI w O.toOracleAccess (fun j => ω (c1.pos + j)) z M Δ c1.st.lo c1.st.r c1.st.bs)
    (F8.RI_init w O.toOracleAccess _ z M Δ c1.st.lo c1.st.r c1.st.bs)
    (F8.RI_step w O.toOracleAccess _ z M Δ c1.st.lo c1.st.r c1.st.bs) c2 h2
  have hdone : c2.st.pc = .done := F8.recStep_halt w _ hhalt
  obtain ⟨hZ, hM2, hΔ, hX, hr, ⟨hex, hen, -, -, he3⟩, -, h2', -, -, h5, h6, h7, h8⟩ := hRI
  have hed := h2' (by rw [hdone]; decide)
  obtain ⟨haHe, haLe, hu, hu4⟩ := he3 hed
  obtain ⟨⟨hsv, hκ⟩, hbi⟩ := h5 (by simp [hdone])
  obtain ⟨-, hbs2⟩ := hbi
  have haL := h6 (by simp [hdone])
  have haH := h7 (by simp [hdone])
  obtain ⟨hUm, hUp, hV⟩ := h8 hdone
  dsimp only
  rw [hΔ, hM2] at hsv
  rw [hM2] at hκ
  set X := c1.st.lo with hXdef
  set j := c2.st.est.j with hj
  set u := c2.st.est.u with hudef
  set sv := c2.st.sv with hsvdef
  set κ := c2.st.κ with hκdef
  -- EstimatePMF bounds
  have hest := F8A.est_bounds (O.F X) (cdfPrev O.F X) c2.st.est.aHi c2.st.est.aLo (2 ^ (j + 1))
    (by positivity) (by rw [haHe]; exact F8A.hi_err O hO X (j + 1))
    (by rw [haLe]; exact F8A.low_err O hO X (j + 1)) (by omega)
  rw [← hu] at hest
  have hpmf : pmf O.F X = O.F X - cdfPrev O.F X := rfl
  rw [← hpmf] at hest
  have hf1 : pmf O.F X ≤ 1 := by
    rw [hpmf]; linarith [F8A.cdf_le_one O hO X, F8A.cdfPrev_nonneg O hO X]
  -- the exponent e
  have hA : (0:ℤ) < (Δ : ℤ) * 2 ^ (j + 1) := by
    have : (0:ℤ) < Δ := by omega
    positivity
  have hB : (0:ℤ) < (M : ℤ) * u := mul_pos (by omega) (by omega)
  have hc := F8.clr_spec w _ _ hA hB
  set e := (ceilLog2Ratio w ((Δ : ℤ) * 2 ^ (j + 1)) ((M : ℤ) * u)).val with he
  push_cast at hc
  have hsvb := F8A.sv_bounds (Δ : ℝ) (M : ℝ) (u : ℝ) (2 ^ (j + 1)) (pmf O.F X) e
    (by exact_mod_cast hM) (by exact_mod_cast hMΔ) (by positivity) hest.1 hest.2 hf1 hc.1 hc.2
  rw [← hsv] at hsvb
  -- κ and the denominator
  have hc2 := F8.clr_spec w (M : ℤ) 1 (by omega) one_pos
  set cm := (ceilLog2Ratio w (M : ℤ) 1).val with hcm
  push_cast at hc2
  have hcm0 : 0 ≤ cm := by
    by_contra hneg
    have : (2:ℝ) ^ cm ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
    norm_num at this
    linarith [hc2.1]
  have hMcm : (M : ℝ) ≤ 2 ^ cm.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hcm0]; linarith [hc2.1]
  have hK : (0:ℝ) < 2 ^ (κ + 1) := by positivity
  have hsK : 2 * ((M : ℝ) * 2 ^ sv) ≤ 2 ^ (κ + 1) := by
    rw [hκ, pow_succ, pow_add]
    have : (0:ℝ) ≤ 2 ^ sv := by positivity
    nlinarith
  have hs0 : (0:ℝ) ≤ (M : ℝ) * 2 ^ sv := by positivity
  have hKz : (0:ℤ) < 2 ^ (κ + 1) := by positivity
  -- U⁺
  have hfu := F8A.fdiv_bounds ((M : ℤ) * 2 ^ sv * (c2.st.aHi - 1)) (2 ^ (κ + 1)) hKz
  rw [← hUp] at hfu
  push_cast at hfu
  have hupb := F8A.up_bounds (O.F X) ((M : ℝ) * 2 ^ sv) (2 ^ (κ + 1)) c2.st.aHi c2.st.Up hs0 hK hsK
    (by rw [haH]; exact F8A.hi_err O hO X (κ + 1)) hfu.1 hfu.2
  -- U⁻
  have hfm := F8A.fdiv_bounds (-((M : ℤ) * 2 ^ sv * (c2.st.aLo + 1))) (2 ^ (κ + 1)) hKz
  have hUmr : (c2.st.Um : ℝ) = -((Int.fdiv (-((M : ℤ) * 2 ^ sv * (c2.st.aLo + 1))) (2 ^ (κ + 1)) : ℤ) : ℝ) := by
    rw [hUm]; push_cast; ring
  push_cast at hfm
  have hUm1 : (M : ℝ) * 2 ^ sv * (c2.st.aLo + 1) / 2 ^ (κ + 1) ≤ c2.st.Um := by
    rw [hUmr]; rw [neg_div] at hfm; linarith [hfm.1]
  have hUm2 : (c2.st.Um : ℝ) < (M : ℝ) * 2 ^ sv * (c2.st.aLo + 1) / 2 ^ (κ + 1) + 1 := by
    rw [hUmr]; rw [neg_div] at hfm; linarith [hfm.2]
  have humb := F8A.um_bounds (cdfPrev O.F X) ((M : ℝ) * 2 ^ sv) (2 ^ (κ + 1)) c2.st.aLo c2.st.Um
    hs0 hK hsK (by rw [haL]; exact F8A.low_err O hO X (κ + 1)) hUm1 hUm2
  -- V
  have hbv' : ∀ m, bitsValue (fun j => ω (c1.pos + j)) 0 m = bitsValue ω c1.st.r m := by
    intro m; simp only [bitsValue, zero_add, hpos1]
  rw [hr] at hbs2
  have hlow : (if c1.st.r ≤ sv then (c2.st.bs : ℤ) else Int.fdiv (c2.st.bs : ℤ) (2 ^ (c1.st.r - sv)))
      = (bitsValue ω 0 sv : ℤ) := by
    rcases lt_trichotomy c1.st.r sv with hlt | heq | hgt
    · rw [if_pos hlt.le, hbs2, if_pos hlt, hbv', hbs1]
      have := F8.bv_add ω 0 c1.st.r (sv - c1.st.r)
      rw [Nat.add_sub_cancel' hlt.le, zero_add] at this
      rw [this]; push_cast; ring
    · rw [if_pos heq.le, hbs2, if_neg (by omega), hbs1, heq]
    · rw [if_neg (not_le.2 hgt), hbs2, if_neg (by omega), hbs1]
      exact F8.bv_div ω _ _ hgt.le
  have hVr : (c2.st.V : ℝ) = (z : ℝ) * 2 ^ sv + (bitsValue ω 0 sv : ℝ) := by
    rw [hV, hlow]; push_cast; ring
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := F8.coinFrac_split ω sv
  have hMr : (M : ℝ) ≠ 0 := by
    have : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hQ : (2:ℝ) ^ sv * M * Qvar M z ω = z * 2 ^ sv + 2 ^ sv * coinFraction ω := by
    unfold Qvar; field_simp
  have hcomm : (2:ℝ) ^ sv * M = M * 2 ^ sv := mul_comm _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomm] at *; linarith [hsvb.1]
  · linarith [hsvb.2]
  · rw [hcomm]; exact hupb.1
  · rw [hcomm]; exact hupb.2
  · rw [hcomm]; exact humb.1
  · rw [hcomm]; exact humb.2
  · rw [hQ, hVr, hτ]; linarith
  · rw [hQ, hVr, hτ]; linarith
