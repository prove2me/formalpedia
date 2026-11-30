-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:37:23.729137+00:00
-- url     : https://prove2.me/submissions/d7015075-108b-408c-95c1-75bdb7d386f4

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_27.hex_92.Thm_OnlineRealSampling_Exact_proposition_5_1
import Theorems.hex_c2.hex_10.Thm_OnlineRealSampling_Exact_Aux_qvar_uniform

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.F7

lemma undecided_close (qn qd a : ℤ) (t : ℕ) (Fm Q : ℝ) (hqd : 0 < qd)
    (h1 : ¬ (a + 1) * qd ≤ qn * 2 ^ (t + 1))
    (h2 : ¬ qn * 2 ^ (t + 1) + 4 * qd ≤ (a - 1) * qd)
    (hF : |Fm - (a : ℝ) / 2 ^ (t + 1)| < 1 / 2 ^ (t + 1))
    (hQ1 : (qn : ℝ) / qd ≤ Q) (hQ2 : Q ≤ (qn : ℝ) / qd + 2 / 2 ^ t) :
    |Fm - Q| < 3 / 2 ^ t := by
  have hd : (0:ℝ) < qd := by exact_mod_cast hqd
  have h1' : (qn : ℝ) * 2 ^ (t + 1) < (a + 1) * qd := by
    have := lt_of_not_ge h1; exact_mod_cast this
  have h2' : ((a : ℝ) - 1) * qd < qn * 2 ^ (t + 1) + 4 * qd := by
    have := lt_of_not_ge h2; exact_mod_cast this
  have hP0 : (0:ℝ) < 2 ^ t := by positivity
  have hpow : (2:ℝ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  rw [hpow] at h1' h2' hF
  set P : ℝ := 2 ^ t with hP
  set q := (qn : ℝ) / qd with hq
  have hqq : (qn : ℝ) = q * qd := by rw [hq]; field_simp
  rw [hqq] at h1' h2'
  have e1 : q * (2 * P) < a + 1 := by
    by_contra hc
    have hc' : (a + 1 : ℝ) ≤ q * (2 * P) := le_of_not_gt hc
    have := mul_le_mul_of_nonneg_right hc' hd.le
    nlinarith
  have e2 : (a:ℝ) - 1 < q * (2 * P) + 4 := by
    by_contra hc
    have hc' : q * (2 * P) + 4 ≤ (a:ℝ) - 1 := le_of_not_gt hc
    have := mul_le_mul_of_nonneg_right hc' hd.le
    nlinarith
  rw [abs_lt] at hF
  obtain ⟨f1, f2⟩ := hF
  have hP2 : (0:ℝ) < 2 * P := by positivity
  have g1 : (a:ℝ) - 1 < Fm * (2 * P) := by
    have := mul_lt_mul_of_pos_right f1 hP2
    have e : (-(1 / (2 * P))) * (2 * P) = -1 := by field_simp
    have e' : (Fm - a / (2 * P)) * (2 * P) = Fm * (2 * P) - a := by field_simp
    linarith
  have g2 : Fm * (2 * P) < a + 1 := by
    have := mul_lt_mul_of_pos_right f2 hP2
    have e : (1 / (2 * P)) * (2 * P) = 1 := by field_simp
    have e' : (Fm - a / (2 * P)) * (2 * P) = Fm * (2 * P) - a := by field_simp
    linarith
  have k1 : q * P ≤ Q * P := mul_le_mul_of_nonneg_right hQ1 hP0.le
  have k2 : Q * P ≤ q * P + 2 := by
    have := mul_le_mul_of_nonneg_right hQ2 hP0.le
    have e : (q + 2 / P) * P = q * P + 2 := by field_simp
    linarith
  rw [abs_lt]
  constructor
  · rw [neg_lt, lt_div_iff₀ hP0]; nlinarith
  · rw [lt_div_iff₀ hP0]; nlinarith


open OnlineRealSampling.Exact

variable (w : ℕ)

/-- successor state of a decide step -/
def decNext (s : ISState) : ISState :=
  if (s.ans + 1) * s.qd ≤ s.qn * 2 ^ (s.t + 1) then { s with lo := s.mid + 1, pc := .head }
  else if s.qn * 2 ^ (s.t + 1) + 4 * s.qd ≤ (s.ans - 1) * s.qd then
    { s with hi := some s.mid, pc := .head }
  else if bitLen (s.M : ℤ) ≤ s.t + 1 then { s with t := s.t + 1, pc := .bit }
  else
    { s with
        t := s.t + 1
        qn := (approxDivision w s.Z s.M (s.t + 2)).val.1 * 2 ^ (s.t + 2) -
          (approxDivision w s.Z s.M (s.t + 2)).val.2
        qd := (approxDivision w s.Z s.M (s.t + 2)).val.2 * 2 ^ (s.t + 2)
        pc := .head }

lemma step_decide (s : ISState) (h : s.pc = .decide) :
    ∃ nx, isStep w s = .compute nx ∧ nx.val = decNext w s := by
  unfold isStep; rw [h]
  refine ⟨_, rfl, ?_⟩
  unfold decNext
  simp only [bind, pure, pow2, addZ, mulZ, leZ, subZ, bitLengthZ, bigOp, shlZ]
  by_cases h1 : (s.ans + 1) * s.qd ≤ s.qn * 2 ^ (s.t + 1)
  · simp [h1]
  by_cases h2 : s.qn * 2 ^ (s.t + 1) + 4 * s.qd ≤ (s.ans - 1) * s.qd
  · simp [h1, h2]
  by_cases h3 : bitLen (s.M : ℤ) ≤ s.t + 1
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]


lemma step_head_none (s : ISState) (h : s.pc = .head) (hh : s.hi = none) :
    ∃ nx, isStep w s = .compute nx ∧ nx.val = { s with mid := 2 * s.lo, pc := .ask } := by
  unfold isStep; rw [h, hh]
  refine ⟨_, rfl, ?_⟩
  simp only [bind, pure, mulZ, bigOp]
  rw [show (2 * (s.lo:ℤ)).toNat = 2 * s.lo by omega]

lemma step_head_go (s : ISState) (hd : ℕ) (h : s.pc = .head) (hh : s.hi = some hd)
    (hlt : s.lo < hd) :
    ∃ nx, isStep w s = .compute nx ∧ nx.val = { s with mid := (s.lo + hd) / 2, pc := .ask } := by
  unfold isStep; rw [h, hh]
  refine ⟨_, rfl, ?_⟩
  simp only [bind, pure, ltZ, addZ, shrZ, bigOp]
  have hc : ((s.lo : ℤ) < hd) := by omega
  have e : (Int.fdiv ((s.lo : ℤ) + hd) 2).toNat = (s.lo + hd) / 2 := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]; omega
  simp [hc, e]

lemma step_head_stop (s : ISState) (hd : ℕ) (h : s.pc = .head) (hh : s.hi = some hd)
    (hlt : ¬ s.lo < hd) :
    ∃ nx, isStep w s = .compute nx ∧ nx.val = { s with pc := .done } := by
  unfold isStep; rw [h, hh]
  refine ⟨_, rfl, ?_⟩
  simp only [bind, pure, ltZ, bigOp]
  have hc : ¬ ((s.lo : ℤ) < hd) := by omega
  simp [hc]

lemma step_ask (s : ISState) (h : s.pc = .ask) :
    isStep w s = .query s.mid (s.t + 1) (fun a => pure { s with ans := a, pc := .decide }) := by
  unfold isStep; rw [h]

lemma step_bit (s : ISState) (h : s.pc = .bit) :
    ∃ nx, isStep w s = .coin nx ∧ ∀ b, (nx b).val.pc = .head ∧ (nx b).val.lo = s.lo ∧
      (nx b).val.hi = s.hi ∧ (nx b).val.t = s.t ∧ (nx b).val.Z = s.Z ∧ (nx b).val.M = s.M ∧
      (nx b).val.qd = (s.M : ℤ) * 2 ^ (s.r + 1) := by
  unfold isStep; rw [h]
  refine ⟨_, rfl, fun b => ?_⟩
  simp [bind, pure, shlZ, addZ, bigOp]

lemma step_done (s : ISState) (h : s.pc = .done) : isStep w s = .halt := by
  unfold isStep; rw [h]

lemma isHalt_iff (s : ISState) : (isStep w s).isHalt = true ↔ s.pc = .done := by
  cases hpc : s.pc
  · cases hh : s.hi with
    | none => obtain ⟨nx, h1, -⟩ := step_head_none w s hpc hh; simp [h1, Action.isHalt]
    | some hd =>
      by_cases hl : s.lo < hd
      · obtain ⟨nx, h1, -⟩ := step_head_go w s hd hpc hh hl; simp [h1, Action.isHalt]
      · obtain ⟨nx, h1, -⟩ := step_head_stop w s hd hpc hh hl; simp [h1, Action.isHalt]
  · simp [step_ask w s hpc, Action.isHalt]
  · obtain ⟨nx, h1, -⟩ := step_decide w s hpc; simp [h1, Action.isHalt]
  · obtain ⟨nx, h1, -⟩ := step_bit w s hpc; simp [h1, Action.isHalt]
  · simp [step_done w s hpc, Action.isHalt]

/-! generic advance lemmas -/
section Adv
variable {σ : Type} (A : Machine σ) (O : OracleAccess) (ω : ℕ → Bool) (c : Config σ)

lemma adv_compute (nx : Charged σ) (h : A.step c.st = .compute nx) :
    (A.advance O w ω c).st = nx.val := by
  simp [Machine.advance, h, Config.apply]

lemma adv_coin (nx : Bool → Charged σ) (h : A.step c.st = .coin nx) :
    (A.advance O w ω c).st = (nx (ω c.pos)).val := by
  simp [Machine.advance, h, Config.apply]

lemma adv_query (x k : ℕ) (nx : ℤ → Charged σ) (h : A.step c.st = .query x k nx) :
    (A.advance O w ω c).st = (nx (O.φ x k)).val := by
  simp [Machine.advance, h, Config.apply]

lemma adv_halt (h : A.step c.st = .halt) : A.advance O w ω c = c := by
  simp [Machine.advance, h]

end Adv


lemma approx_pos (a b : ℤ) (k : ℕ) (hb : 0 < b) : 0 < (approxDivision w a b k).val.2 := by
  unfold approxDivision
  simp only [bind, pure, bitLengthZ, shrZ, bigOp]
  by_cases hk : bitLen b ≤ k + 1
  · simp [hk, hb]
  · simp only [hk, ite_false]
    show 0 < Int.fdiv b (2 ^ (bitLen b - (k + 1)))
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)]
    apply Int.le_ediv_of_mul_le (by positivity)
    have h1 : 2 ^ (bitLen b - (k + 1)) ≤ b.natAbs := by
      rw [← Nat.lt_size]; unfold bitLen at hk ⊢; omega
    have h2 : ((2 ^ (bitLen b - (k + 1)) : ℕ) : ℤ) ≤ (b.natAbs : ℤ) := by exact_mod_cast h1
    rw [Int.natAbs_of_nonneg hb.le] at h2
    push_cast at h2; linarith

section Run
variable (O : OracleAccess) (M z : ℕ) (ω : ℕ → Bool)

/-- iterates of IntervalSample -/
noncomputable def S (n : ℕ) : Config ISState :=
  (intervalSample w).iter O w ω (ISState.init z M) n

lemma S_succ (n : ℕ) : S w O M z ω (n + 1) = (intervalSample w).advance O w ω (S w O M z ω n) :=
  Function.iterate_succ_apply' _ _ _

lemma S_zero : (S w O M z ω 0).st = ISState.init z M := rfl

lemma T_head_none (n : ℕ) (h : (S w O M z ω n).st.pc = .head) (hh : (S w O M z ω n).st.hi = none) :
    (S w O M z ω (n + 1)).st = { (S w O M z ω n).st with mid := 2 * (S w O M z ω n).st.lo, pc := .ask } := by
  obtain ⟨nx, h1, h2⟩ := step_head_none w _ h hh
  rw [S_succ, adv_compute w _ O ω _ nx h1, h2]

lemma T_head_go (n hd : ℕ) (h : (S w O M z ω n).st.pc = .head) (hh : (S w O M z ω n).st.hi = some hd)
    (hl : (S w O M z ω n).st.lo < hd) :
    (S w O M z ω (n + 1)).st = { (S w O M z ω n).st with mid := ((S w O M z ω n).st.lo + hd) / 2, pc := .ask } := by
  obtain ⟨nx, h1, h2⟩ := step_head_go w _ hd h hh hl
  rw [S_succ, adv_compute w _ O ω _ nx h1, h2]

lemma T_head_stop (n hd : ℕ) (h : (S w O M z ω n).st.pc = .head) (hh : (S w O M z ω n).st.hi = some hd)
    (hl : ¬ (S w O M z ω n).st.lo < hd) :
    (S w O M z ω (n + 1)).st = { (S w O M z ω n).st with pc := .done } := by
  obtain ⟨nx, h1, h2⟩ := step_head_stop w _ hd h hh hl
  rw [S_succ, adv_compute w _ O ω _ nx h1, h2]

lemma T_ask (n : ℕ) (h : (S w O M z ω n).st.pc = .ask) :
    (S w O M z ω (n + 1)).st = { (S w O M z ω n).st with
      ans := O.φ (S w O M z ω n).st.mid ((S w O M z ω n).st.t + 1), pc := .decide } := by
  rw [S_succ, adv_query w _ O ω _ _ _ _ (step_ask w _ h)]; rfl

lemma T_decide (n : ℕ) (h : (S w O M z ω n).st.pc = .decide) :
    (S w O M z ω (n + 1)).st = decNext w (S w O M z ω n).st := by
  obtain ⟨nx, h1, h2⟩ := step_decide w _ h
  rw [S_succ, adv_compute w _ O ω _ nx h1, h2]

lemma T_bit (n : ℕ) (h : (S w O M z ω n).st.pc = .bit) :
    let s' := (S w O M z ω (n + 1)).st; let s := (S w O M z ω n).st
    s'.pc = .head ∧ s'.lo = s.lo ∧ s'.hi = s.hi ∧ s'.t = s.t ∧ s'.Z = s.Z ∧ s'.M = s.M ∧
      s'.qd = (s.M : ℤ) * 2 ^ (s.r + 1) := by
  obtain ⟨nx, h1, h2⟩ := step_bit w _ h
  intro s' s
  have e : s' = (nx (ω (S w O M z ω n).pos)).val := by
    show (S w O M z ω (n + 1)).st = _
    rw [S_succ, adv_coin w _ O ω _ nx h1]
  rw [e]; exact h2 _

lemma T_done (n : ℕ) (h : (S w O M z ω n).st.pc = .done) : S w O M z ω (n + 1) = S w O M z ω n := by
  rw [S_succ, adv_halt w _ O ω _ (step_done w _ h)]

lemma S_inv (hM : 1 ≤ M) (n : ℕ) :
    (S w O M z ω n).st.Z = z ∧ (S w O M z ω n).st.M = M ∧ 0 < (S w O M z ω n).st.qd := by
  induction n with
  | zero => simp [S_zero, ISState.init]
  | succ n ih =>
    obtain ⟨hZ, hMM, hq⟩ := ih
    cases hpc : (S w O M z ω n).st.pc
    · cases hh : (S w O M z ω n).st.hi with
      | none => rw [T_head_none w O M z ω n hpc hh]; exact ⟨hZ, hMM, hq⟩
      | some hd =>
        by_cases hl : (S w O M z ω n).st.lo < hd
        · rw [T_head_go w O M z ω n hd hpc hh hl]; exact ⟨hZ, hMM, hq⟩
        · rw [T_head_stop w O M z ω n hd hpc hh hl]; exact ⟨hZ, hMM, hq⟩
    · rw [T_ask w O M z ω n hpc]; exact ⟨hZ, hMM, hq⟩
    · rw [T_decide w O M z ω n hpc]
      unfold decNext
      split_ifs
      · exact ⟨hZ, hMM, hq⟩
      · exact ⟨hZ, hMM, hq⟩
      · exact ⟨hZ, hMM, hq⟩
      · refine ⟨hZ, hMM, ?_⟩
        dsimp only
        have := approx_pos w ((S w O M z ω n).st.Z : ℤ) ((S w O M z ω n).st.M : ℤ)
          ((S w O M z ω n).st.t + 2) (by rw [hMM]; omega)
        positivity
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := T_bit w O M z ω n hpc
      refine ⟨by rw [a5, hZ], by rw [a6, hMM], ?_⟩
      rw [a7, hMM]; positivity
    · rw [T_done w O M z ω n hpc]; exact ⟨hZ, hMM, hq⟩

end Run


section Term
variable (O : CDFOracle) (M z : ℕ) (ω : ℕ → Bool)

lemma P51 (hO : O.Valid) (hM : 1 ≤ M) (hz : z < M) (n : ℕ)
    (h : (S w O.toOracleAccess M z ω n).st.pc = .head) :
    (((S w O.toOracleAccess M z ω n).st.r : ℤ) =
        max 0 (((S w O.toOracleAccess M z ω n).st.t : ℤ) - (Nat.log 2 M : ℤ))) ∧
      (S w O.toOracleAccess M z ω n).st.qhat ≤ Qvar M z ω ∧
      Qvar M z ω ≤ (S w O.toOracleAccess M z ω n).st.qhat + 2 / 2 ^ (S w O.toOracleAccess M z ω n).st.t ∧
      cdfPrev O.F (S w O.toOracleAccess M z ω n).st.lo ≤ Qvar M z ω ∧
      Qvar M z ω ≤ (match (S w O.toOracleAccess M z ω n).st.hi with
          | none => 1
          | some h => O.F h) :=
  proposition_5_1 w O hO M z hM hz ω n h

/-- potential -/
def Phi (x T0 : ℕ) (hi : Option ℕ) (lo t : ℕ) : ℕ :=
  (match hi with | none => 3 * x + 2 - lo | some h => h - lo) + (T0 - t)

lemma loop (hO : O.Valid) (hM : 1 ≤ M) (hz : z < M) (x T0 : ℕ) (δ : ℝ)
    (hδ : ∀ m t : ℕ, |O.F m - Qvar M z ω| < 3 / 2 ^ t → δ < 3 / 2 ^ t)
    (hT0 : 3 / 2 ^ T0 < δ)
    (hlo : ∀ n, (S w O.toOracleAccess M z ω n).st.pc = .head → (S w O.toOracleAccess M z ω n).st.lo ≤ x)
    (n : ℕ) (h : (S w O.toOracleAccess M z ω n).st.pc = .head)
    (hc : (S w O.toOracleAccess M z ω n).st.hi = none ∨
      ∃ hd, (S w O.toOracleAccess M z ω n).st.hi = some hd ∧ (S w O.toOracleAccess M z ω n).st.lo < hd) :
    ∃ n', (S w O.toOracleAccess M z ω n').st.pc = .head ∧
      Phi x T0 (S w O.toOracleAccess M z ω n').st.hi (S w O.toOracleAccess M z ω n').st.lo
        (S w O.toOracleAccess M z ω n').st.t <
      Phi x T0 (S w O.toOracleAccess M z ω n).st.hi (S w O.toOracleAccess M z ω n).st.lo
        (S w O.toOracleAccess M z ω n).st.t := by
  set s := (S w O.toOracleAccess M z ω n).st with hs
  have hlox : s.lo ≤ x := hlo n h
  obtain ⟨m, hs1, hm1, hm2⟩ : ∃ m, (S w O.toOracleAccess M z ω (n + 1)).st =
      { s with mid := m, pc := .ask } ∧ (s.hi = none → m = 2 * s.lo) ∧
      (∀ hd, s.hi = some hd → s.lo ≤ m ∧ m < hd) := by
    rcases hc with hh | ⟨hd, hh, hl⟩
    · exact ⟨_, T_head_none w _ M z ω n h hh, fun _ => rfl, fun hd (h' : s.hi = some hd) => (by rw [hh] at h'; cases h')⟩
    · refine ⟨_, T_head_go w _ M z ω n hd h hh hl, fun (h' : s.hi = none) => (by rw [hh] at h'; cases h'), ?_⟩
      intro hd' h'; rw [hh] at h'; cases h'; rw [← hs]; omega
  have hs2 : (S w O.toOracleAccess M z ω (n + 1 + 1)).st =
      { s with mid := m, ans := O.φ m (s.t + 1), pc := .decide } := by
    rw [T_ask w _ M z ω (n + 1) (by rw [hs1]), hs1]
  have hs3 : (S w O.toOracleAccess M z ω (n + 1 + 1 + 1)).st =
      decNext w { s with mid := m, ans := O.φ m (s.t + 1), pc := .decide } := by
    rw [T_decide w _ M z ω (n + 1 + 1) (by rw [hs2]), hs2]
  have hPhi_lo : ∀ lo', s.lo < lo' → (∀ hd, s.hi = some hd → lo' ≤ hd) →
      Phi x T0 s.hi lo' s.t < Phi x T0 s.hi s.lo s.t := by
    intro lo' h1 h2
    unfold Phi
    cases hh : s.hi with
    | none => simp only; omega
    | some hd => have := h2 hd hh; have := hm2 hd hh; simp only; omega
  by_cases h1 : (O.φ m (s.t + 1) + 1) * s.qd ≤ s.qn * 2 ^ (s.t + 1)
  · refine ⟨n + 1 + 1 + 1, ?_, ?_⟩
    · rw [hs3]; unfold decNext; simp [h1]
    · have e : (S w O.toOracleAccess M z ω (n + 1 + 1 + 1)).st = { s with mid := m, ans := O.φ m (s.t + 1), lo := m + 1, pc := .head } := by rw [hs3]; unfold decNext; simp [h1]
      rw [e]
      apply hPhi_lo
      · dsimp only
        cases hh : s.hi with
        | none => have := hm1 hh; omega
        | some hd => have := hm2 hd hh; omega
      · intro hd hh; have := hm2 hd hh; dsimp only; omega
  by_cases h2 : s.qn * 2 ^ (s.t + 1) + 4 * s.qd ≤ (O.φ m (s.t + 1) - 1) * s.qd
  · refine ⟨n + 1 + 1 + 1, ?_, ?_⟩
    · rw [hs3]; unfold decNext; simp [h1, h2]
    · have e : (S w O.toOracleAccess M z ω (n + 1 + 1 + 1)).st = { s with mid := m, ans := O.φ m (s.t + 1), hi := some m, pc := .head } := by rw [hs3]; unfold decNext; simp [h1, h2]
      rw [e]
      unfold Phi
      cases hh : s.hi with
      | none => have := hm1 hh; simp only; omega
      | some hd => have := hm2 hd hh; simp only; omega
  -- undecided: t < T0
  have htT : s.t < T0 := by
    obtain ⟨-, q1, q2, -, -⟩ := P51 w O M z ω hO hM hz n h
    have hqd := (S_inv w O.toOracleAccess M z ω hM n).2.2
    have hcl := undecided_close s.qn s.qd (O.φ m (s.t + 1)) s.t (O.F m) (Qvar M z ω) hqd h1 h2
      (by have := hO.approx_err m (s.t + 1); unfold CDFOracle.approx at this; exact this) q1 q2
    have := hδ m s.t hcl
    by_contra hc
    have : (3:ℝ) / 2 ^ s.t ≤ 3 / 2 ^ T0 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hPt : Phi x T0 s.hi s.lo (s.t + 1) < Phi x T0 s.hi s.lo s.t := by
    unfold Phi; omega
  by_cases h3 : bitLen (M : ℤ) ≤ s.t + 1
  · have hM' : s.M = M := (S_inv w O.toOracleAccess M z ω hM n).2.1
    have e : (S w O.toOracleAccess M z ω (n + 1 + 1 + 1)).st = { s with mid := m, ans := O.φ m (s.t + 1), t := s.t + 1, pc := .bit } := by rw [hs3]; unfold decNext; simp [h1, h2, hM', h3]
    obtain ⟨a1, a2, a3, a4, -, -, -⟩ := T_bit w _ M z ω (n + 1 + 1 + 1) (by rw [e])
    refine ⟨n + 1 + 1 + 1 + 1, a1, ?_⟩
    rw [a2, a3, a4, e]; exact hPt
  · have hM' : s.M = M := (S_inv w O.toOracleAccess M z ω hM n).2.1
    refine ⟨n + 1 + 1 + 1, ?_, ?_⟩
    · rw [hs3]; unfold decNext; simp [h1, h2, hM', h3]
    · have e1 : (S w O.toOracleAccess M z ω (n + 1 + 1 + 1)).st.lo = s.lo := by
        rw [hs3]; unfold decNext; simp [h1, h2, hM', h3]
      have e2 : (S w O.toOracleAccess M z ω (n + 1 + 1 + 1)).st.hi = s.hi := by
        rw [hs3]; unfold decNext; simp [h1, h2, hM', h3]
      have e3 : (S w O.toOracleAccess M z ω (n + 1 + 1 + 1)).st.t = s.t + 1 := by
        rw [hs3]; unfold decNext; simp [h1, h2, hM', h3]
      rw [e1, e2, e3]; exact hPt

end Term


section Main
variable (O : CDFOracle) (M z : ℕ) (ω : ℕ → Bool)

theorem is_halts (hO : O.Valid) (hM : 1 ≤ M) (hz : z < M)
    (hQF : Qvar M z ω ∉ Set.range O.F) (hQ1 : Qvar M z ω < 1) :
    (intervalSample w).Halts O.toOracleAccess w ω (ISState.init z M) := by
  classical
  have hex : ∃ y, Qvar M z ω < O.F y :=
    (hO.cdf.tendsto_one.eventually (lt_mem_nhds hQ1)).exists
  set x := Nat.find hex with hxdef
  have hx : Qvar M z ω < O.F x := Nat.find_spec hex
  have hxmin : ∀ y < x, O.F y ≤ Qvar M z ω := fun y hy => le_of_not_gt (Nat.find_min hex hy)
  have hFne : ∀ y, O.F y ≠ Qvar M z ω := fun y h => hQF ⟨y, h⟩
  set δ : ℝ := min (O.F x - Qvar M z ω) (if x = 0 then 1 else Qvar M z ω - O.F (x - 1)) with hδdef
  have hδpos : 0 < δ := by
    apply lt_min (by linarith)
    split_ifs with h0
    · norm_num
    · have h1 := hxmin (x - 1) (by omega)
      have h2 := hFne (x - 1)
      exact sub_pos.2 (lt_of_le_of_ne h1 h2)
  have hδ : ∀ m t : ℕ, |O.F m - Qvar M z ω| < 3 / 2 ^ t → δ < 3 / 2 ^ t := by
    intro m t hmt
    rw [abs_lt] at hmt
    by_cases hmx : x ≤ m
    · have : O.F x ≤ O.F m := hO.cdf.mono hmx
      have : δ ≤ O.F x - Qvar M z ω := min_le_left _ _
      linarith
    · have hx0 : x ≠ 0 := by omega
      have : O.F m ≤ O.F (x - 1) := hO.cdf.mono (by omega)
      have : δ ≤ Qvar M z ω - O.F (x - 1) := by
        rw [hδdef, if_neg hx0]; exact min_le_right _ _
      linarith
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℕ, (3:ℝ) / 2 ^ T0 < δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < δ / 3)
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨n, ?_⟩
    have : (3:ℝ) / 2 ^ n = 3 * (1 / 2) ^ n := by rw [one_div_pow]; ring
    linarith
  have hlo : ∀ n, (S w O.toOracleAccess M z ω n).st.pc = .head →
      (S w O.toOracleAccess M z ω n).st.lo ≤ x := by
    intro n h
    obtain ⟨-, -, -, h4, -⟩ := P51 w O M z ω hO hM hz n h
    by_contra hc
    have : O.F x ≤ cdfPrev O.F (S w O.toOracleAccess M z ω n).st.lo := by
      unfold cdfPrev; rw [if_neg (by omega)]; exact hO.cdf.mono (by omega)
    linarith
  have key : ∀ k n, (S w O.toOracleAccess M z ω n).st.pc = .head →
      Phi x T0 (S w O.toOracleAccess M z ω n).st.hi (S w O.toOracleAccess M z ω n).st.lo
        (S w O.toOracleAccess M z ω n).st.t ≤ k →
      ∃ m, (intervalSample w).HaltsBy O.toOracleAccess w ω (ISState.init z M) m := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hn hk
      by_cases hstop : ∃ hd, (S w O.toOracleAccess M z ω n).st.hi = some hd ∧
          ¬ (S w O.toOracleAccess M z ω n).st.lo < hd
      · obtain ⟨hd, hh, hl⟩ := hstop
        refine ⟨n + 1, ?_⟩
        show (isStep w (S w O.toOracleAccess M z ω (n + 1)).st).isHalt = true
        rw [isHalt_iff, T_head_stop w _ M z ω n hd hn hh hl]
      · have hc : (S w O.toOracleAccess M z ω n).st.hi = none ∨
            ∃ hd, (S w O.toOracleAccess M z ω n).st.hi = some hd ∧
              (S w O.toOracleAccess M z ω n).st.lo < hd := by
          cases hh : (S w O.toOracleAccess M z ω n).st.hi with
          | none => left; rfl
          | some hd => right; exact ⟨hd, rfl, by by_contra h; exact hstop ⟨hd, hh, h⟩⟩
        obtain ⟨n', hn', hlt⟩ := loop w O M z ω hO hM hz x T0 δ hδ hT0 hlo n hn hc
        exact ih _ (by omega) n' hn' le_rfl
  obtain ⟨m, hm⟩ := key _ 0 (by simp [S_zero, ISState.init]) le_rfl
  exact ⟨m, hm⟩

lemma done_bounds (hO : O.Valid) (hM : 1 ≤ M) (hz : z < M) (n : ℕ)
    (h : (S w O.toOracleAccess M z ω n).st.pc = .done) :
    cdfPrev O.F (S w O.toOracleAccess M z ω n).st.lo ≤ Qvar M z ω ∧
      Qvar M z ω ≤ O.F (S w O.toOracleAccess M z ω n).st.lo := by
  induction n with
  | zero => simp [S_zero, ISState.init] at h
  | succ n ih =>
    cases hpc : (S w O.toOracleAccess M z ω n).st.pc
    · cases hh : (S w O.toOracleAccess M z ω n).st.hi with
      | none => rw [T_head_none w _ M z ω n hpc hh] at h; simp at h
      | some hd =>
        by_cases hl : (S w O.toOracleAccess M z ω n).st.lo < hd
        · rw [T_head_go w _ M z ω n hd hpc hh hl] at h; simp at h
        · rw [T_head_stop w _ M z ω n hd hpc hh hl]
          obtain ⟨-, -, -, h4, h5⟩ := P51 w O M z ω hO hM hz n hpc
          rw [hh] at h5
          simp only at h5 ⊢
          exact ⟨h4, h5.trans (hO.cdf.mono (by omega))⟩
    · rw [T_ask w _ M z ω n hpc] at h; simp at h
    · rw [T_decide w _ M z ω n hpc] at h; unfold decNext at h; split_ifs at h
    · obtain ⟨a1, -⟩ := T_bit w _ M z ω n hpc; rw [a1] at h; cases h
    · rw [T_done w _ M z ω n hpc] at h ⊢; exact ih h

lemma coinFraction_nonneg (ω : ℕ → Bool) : 0 ≤ coinFraction ω := by
  unfold coinFraction
  exact tsum_nonneg fun j => by unfold bitReal; split_ifs <;> positivity

lemma good_ae (hM : 1 ≤ M) :
    ∀ᵐ p ∂(stepMeasure M), Qvar M p.1 p.2 ∉ Set.range O.F ∧ Qvar M p.1 p.2 < 1 := by
  rw [ae_iff]
  have hB : MeasurableSet (Set.range O.F ∪ Set.Ici (1:ℝ)) :=
    (Set.countable_range _).measurableSet.union measurableSet_Ici
  apply measure_mono_null (t := {p | Qvar M p.1 p.2 ∈ Set.range O.F ∪ Set.Ici 1})
  · intro p hp
    simp only [Set.mem_setOf_eq, not_and_or, not_not, not_lt] at hp
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici]
    tauto
  · rw [Aux.qvar_uniform M hM _ hB]
    apply measure_mono_null (t := Set.range O.F ∪ {1})
    · rintro q ⟨hq, hq01⟩
      rcases hq with hq | hq
      · exact Or.inl hq
      · right; simp only [Set.mem_Ici, Set.mem_Icc] at hq hq01; simp only [Set.mem_singleton_iff]
        linarith [hq01.2]
    · exact ((Set.countable_range _).union (Set.countable_singleton 1)).measure_zero _

theorem part_a (hO : O.Valid) (hM : 1 ≤ M) :
    ∀ᵐ p ∂(stepMeasure M), ∃ c : Config ISState,
        intervalSampleOn w O.toOracleAccess M p = some c ∧
        cdfPrev O.F c.st.lo ≤ Qvar M p.1 p.2 ∧ Qvar M p.1 p.2 ≤ O.F c.st.lo ∧
        ∀ y : ℕ, cdfPrev O.F y ≤ Qvar M p.1 p.2 → Qvar M p.1 p.2 ≤ O.F y → y = c.st.lo := by
  classical
  filter_upwards [good_ae O M hM] with p hp
  obtain ⟨hQF, hQ1⟩ := hp
  obtain ⟨z, ω⟩ := p
  simp only at hQF hQ1 ⊢
  have hz : z < M := by
    have hcf := coinFraction_nonneg ω
    have hM0 : (0:ℝ) < M := by exact_mod_cast hM
    unfold Qvar at hQ1
    rw [div_lt_one hM0] at hQ1
    have : (z:ℝ) < M := by linarith
    exact_mod_cast this
  have hH := is_halts w O M z ω hO hM hz hQF hQ1
  have hfind := Nat.find_spec hH
  have hdone : (S w O.toOracleAccess M z ω (Nat.find hH)).st.pc = .done := by
    have := hfind
    unfold Machine.HaltsBy at this
    exact (isHalt_iff w _).1 this
  obtain ⟨b1, b2⟩ := done_bounds w O M z ω hO hM hz _ hdone
  refine ⟨_, ?_, b1, b2, ?_⟩
  · unfold intervalSampleOn Machine.run; rw [dif_pos hH]; rfl
  · intro y hy1 hy2
    have hFne : ∀ y, O.F y ≠ Qvar M z ω := fun y h => hQF ⟨y, h⟩
    set lo := (S w O.toOracleAccess M z ω (Nat.find hH)).st.lo
    have hlt : Qvar M z ω < O.F y := lt_of_le_of_ne hy2 (Ne.symm (hFne y))
    have hlt2 : Qvar M z ω < O.F lo := lt_of_le_of_ne b2 (Ne.symm (hFne lo))
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : O.F y ≤ cdfPrev O.F lo := by
        unfold cdfPrev; rw [if_neg (by omega)]; exact hO.cdf.mono (by omega)
      linarith
    · have : O.F lo ≤ cdfPrev O.F y := by
        unfold cdfPrev; rw [if_neg (by omega)]; exact hO.cdf.mono (by omega)
      linarith

end Main


section Law
variable (O : CDFOracle) (M : ℕ)

lemma isEvent_ae (hO : O.Valid) (hM : 1 ≤ M) (x : ℕ) :
    ∀ᵐ p ∂(stepMeasure M), (p ∈ isEvent w O.toOracleAccess M x ↔
      Qvar M p.1 p.2 ∈ Set.Icc (cdfPrev O.F x) (O.F x)) := by
  filter_upwards [part_a w O M hO hM] with p hp
  obtain ⟨c, hc, h1, h2, h3⟩ := hp
  constructor
  · rintro ⟨c', hc', hx⟩
    rw [hc] at hc'; cases hc'
    rw [← hx]; exact ⟨h1, h2⟩
  · rintro ⟨q1, q2⟩; exact ⟨c, hc, (h3 x q1 q2).symm⟩

lemma cdfPrev_nonneg (hO : O.Valid) (x : ℕ) : 0 ≤ cdfPrev O.F x := by
  unfold cdfPrev; split_ifs
  · exact le_rfl
  · exact hO.cdf.nonneg_zero.trans (hO.cdf.mono (Nat.zero_le _))

lemma F_le_one (hO : O.Valid) (x : ℕ) : O.F x ≤ 1 :=
  hO.cdf.mono.ge_of_tendsto hO.cdf.tendsto_one x

lemma Icc_sub (hO : O.Valid) (x : ℕ) :
    Set.Icc (cdfPrev O.F x) (O.F x) ∩ Set.Icc (0:ℝ) 1 = Set.Icc (cdfPrev O.F x) (O.F x) :=
  Set.inter_eq_left.2 (Set.Icc_subset_Icc (cdfPrev_nonneg O hO x) (F_le_one O hO x))

theorem part_b (hO : O.Valid) (hM : 1 ≤ M) (x : ℕ) :
    stepMeasure M (isEvent w O.toOracleAccess M x) = ENNReal.ofReal (pmf O.F x) := by
  have hae : isEvent w O.toOracleAccess M x
      =ᵐ[stepMeasure M] {p | Qvar M p.1 p.2 ∈ Set.Icc (cdfPrev O.F x) (O.F x)} :=
    Filter.eventuallyEq_set.2 (isEvent_ae w O M hO hM x)
  rw [measure_congr hae, Aux.qvar_uniform M hM _ measurableSet_Icc, Icc_sub O hO x, Real.volume_Icc]
  rfl

theorem part_c (hO : O.Valid) (hM : 1 ≤ M) (x : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    stepMeasure M {p | p ∈ isEvent w O.toOracleAccess M x ∧ Qvar M p.1 p.2 ∈ A} =
      volume (A ∩ Set.Icc (cdfPrev O.F x) (O.F x)) := by
  have hae : {p : ℕ × (ℕ → Bool) | p ∈ isEvent w O.toOracleAccess M x ∧ Qvar M p.1 p.2 ∈ A}
      =ᵐ[stepMeasure M] {p | Qvar M p.1 p.2 ∈ A ∩ Set.Icc (cdfPrev O.F x) (O.F x)} := by
    apply Filter.eventuallyEq_set.2
    filter_upwards [isEvent_ae w O M hO hM x] with p hp
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    rw [hp]; tauto
  rw [measure_congr hae, Aux.qvar_uniform M hM _ (hA.inter measurableSet_Icc), Set.inter_assoc,
    Icc_sub O hO x]

end Law

end OnlineRealSampling.Exact.F7

open OnlineRealSampling.Exact

theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M : ℕ) (hM : 1 ≤ M) :
    (∀ᵐ p ∂(stepMeasure M), ∃ c : Config ISState,
        intervalSampleOn w O.toOracleAccess M p = some c ∧
        cdfPrev O.F c.st.lo ≤ Qvar M p.1 p.2 ∧ Qvar M p.1 p.2 ≤ O.F c.st.lo ∧
        ∀ y : ℕ, cdfPrev O.F y ≤ Qvar M p.1 p.2 → Qvar M p.1 p.2 ≤ O.F y → y = c.st.lo) ∧
      (∀ x : ℕ, stepMeasure M (isEvent w O.toOracleAccess M x) = ENNReal.ofReal (pmf O.F x)) ∧
      (∀ x : ℕ, 0 < pmf O.F x → ∀ A : Set ℝ, MeasurableSet A →
        stepMeasure M {p | p ∈ isEvent w O.toOracleAccess M x ∧ Qvar M p.1 p.2 ∈ A} =
          volume (A ∩ Set.Icc (cdfPrev O.F x) (O.F x))) :=
  ⟨F7.part_a w O M hO hM, fun x => F7.part_b w O M hO hM x,
    fun x _ A hA => F7.part_c w O M hO hM x A hA⟩
