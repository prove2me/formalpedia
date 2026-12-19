-- Prove2me | solution 1 for LogUtilityMarketMaker.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:30:18.352478+00:00
-- url     : https://prove2.me/submissions/33df32d9-0820-498a-ae0f-673f4223322f

import Mathlib
import Definitions.hex_50.hex_ef.Def_LogUtilityMarketMaker_BinarySearch
open Finset

namespace CountingHoeffding

theorem sum_exp_le {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) (lo D : ℝ)
    (hf : ∀ b, lo ≤ f b ∧ f b ≤ lo + D) (t : ℝ) :
    ∑ b, Real.exp (t * (f b - (∑ b', f b') / Fintype.card B)) ≤
      Fintype.card B * Real.exp (D ^ 2 * t ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace B := ⊤
  let μ : MeasureTheory.Measure B := (PMF.uniformOfFintype B).toMeasure
  have hcard : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have key := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := f) (a := lo)
    (b := lo + D) (Measurable.of_discrete).aemeasurable
    (Filter.Eventually.of_forall fun b => hf b)).mgf_le t
  have hint : ∀ g : B → ℝ, ∫ b, g b ∂μ = (∑ b, g b) / Fintype.card B := by
    intro g
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [ProbabilityTheory.mgf, hint, hint] at key
  have hD : ((‖lo + D - lo‖₊ / 2 : NNReal) ^ 2 : NNReal) = (D ^ 2 / 4 : ℝ) := by
    push_cast
    simp only [add_sub_cancel_left, Real.norm_eq_abs]
    rw [div_pow, sq_abs]; norm_num
  rw [hD] at key
  rw [div_le_iff₀ hcard] at key
  calc _ ≤ Real.exp (D ^ 2 / 4 * t ^ 2 / 2) * Fintype.card B := key
    _ = _ := by rw [mul_comm]; congr 2; ring

/-- Counting form of the lower tail of Hoeffding's inequality for `d` i.i.d. uniform draws. -/
theorem card_lower_tail {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) (lo D : ℝ)
    (hD : 0 < D) (hf : ∀ b, lo ≤ f b ∧ f b ≤ lo + D) (d : ℕ) (hd : 0 < d) (s : ℝ)
    (hs : 0 ≤ s) :
    (((univ : Finset (Fin d → B)).filter
        (fun x => ∑ r, f (x r) ≤ d * ((∑ b, f b) / Fintype.card B) - s)).card : ℝ) ≤
      (Fintype.card B : ℝ) ^ d * Real.exp (-(2 * s ^ 2 / (d * D ^ 2))) := by
  classical
  set μ := (∑ b, f b) / Fintype.card B with hμ
  set t : ℝ := 4 * s / (d * D ^ 2) with ht
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have ht0 : 0 ≤ t := by positivity
  -- indicator bound
  have hind : ∀ x : Fin d → B,
      (if ∑ r, f (x r) ≤ d * μ - s then (1 : ℝ) else 0) ≤
        Real.exp (-(t * s)) * ∏ r, Real.exp (-t * (f (x r) - μ)) := by
    intro x
    rw [← Real.exp_sum, ← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      have : ∑ r, -t * (f (x r) - μ) = -t * (∑ r, f (x r) - d * μ) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
      rw [this]; nlinarith
    · exact (Real.exp_pos _).le
  have hsum : ∑ x : Fin d → B, ∏ r, Real.exp (-t * (f (x r) - μ)) =
      (∑ b, Real.exp (-t * (f b - μ))) ^ d := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) b => Real.exp (-t * (f b - μ)))]
    simp
  calc (((univ : Finset (Fin d → B)).filter
        (fun x => ∑ r, f (x r) ≤ d * μ - s)).card : ℝ)
      = ∑ x : Fin d → B, (if ∑ r, f (x r) ≤ d * μ - s then (1 : ℝ) else 0) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
    _ ≤ ∑ x : Fin d → B, Real.exp (-(t * s)) * ∏ r, Real.exp (-t * (f (x r) - μ)) :=
        Finset.sum_le_sum fun x _ => hind x
    _ = Real.exp (-(t * s)) * (∑ b, Real.exp (-t * (f b - μ))) ^ d := by
        rw [← Finset.mul_sum, hsum]
    _ ≤ Real.exp (-(t * s)) * (Fintype.card B * Real.exp (D ^ 2 * (-t) ^ 2 / 8)) ^ d := by
        gcongr
        exact sum_exp_le f lo D hf (-t)
    _ = (Fintype.card B : ℝ) ^ d * Real.exp (-(2 * s ^ 2 / (d * D ^ 2))) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        congr 2
        rw [ht]; field_simp; ring

/-- Upper tail, from the lower tail applied to `-f`. -/
theorem card_upper_tail {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) (lo D : ℝ)
    (hD : 0 < D) (hf : ∀ b, lo ≤ f b ∧ f b ≤ lo + D) (d : ℕ) (hd : 0 < d) (s : ℝ)
    (hs : 0 ≤ s) :
    (((univ : Finset (Fin d → B)).filter
        (fun x => d * ((∑ b, f b) / Fintype.card B) + s ≤ ∑ r, f (x r))).card : ℝ) ≤
      (Fintype.card B : ℝ) ^ d * Real.exp (-(2 * s ^ 2 / (d * D ^ 2))) := by
  have h := card_lower_tail (fun b => -f b) (-(lo + D)) D hD
    (fun b => ⟨by linarith [(hf b).2], by linarith [(hf b).1]⟩) d hd s hs
  convert h using 4 with x
  simp only [Finset.sum_neg_distrib, neg_div, mul_neg]
  constructor <;> intro h <;> linarith

end CountingHoeffding

namespace LogUtilityMarketMaker.Aux

variable {N : ℕ}

theorem le_qmax (hN : 1 ≤ N) (q : Fin N → ℝ) (j : Fin N) : q j ≤ qmax q := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact le_ciSup (Finite.bddAbove_range q) j

/-- Growth of `U`: for `q ≥ 0` and `qmax < x ≤ y`, `log (y/x) ≤ U y − U x`. -/
theorem log_div_le_utility_sub (hN : 1 ≤ N) (q : Fin N → ℝ) (hq : ∀ j, 0 ≤ q j) {x y : ℝ}
    (hx : qmax q < x) (hxy : x ≤ y) :
    Real.log (y / x) ≤ utility q y - utility q x := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold utility
  rw [Fintype.card_fin, ← mul_sub, ← Finset.sum_sub_distrib]
  have hconst : Real.log (y / x) = 1 / (N : ℝ) * ∑ _j : Fin N, Real.log (y / x) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  rw [hconst]
  gcongr with j _
  have hj := le_qmax hN q j
  have hxq : 0 < x - q j := by linarith
  have hx0 : 0 < x := by linarith [hq j]
  rw [← Real.log_div (by linarith) hxq.ne']
  apply Real.log_le_log (div_pos (by linarith) hx0)
  rw [div_le_div_iff₀ hx0 hxq]
  nlinarith [hq j]

/-- The set whose infimum defines `C(q)`. -/
theorem cost_le_of_mem {C0 : ℝ} (q : Fin N → ℝ) {c : ℝ} (hc : qmax q < c)
    (hU : Real.log C0 ≤ utility q c) : cost C0 q ≤ c :=
  csInf_le ⟨qmax q, fun _ hx => hx.1.le⟩ ⟨hc, hU⟩

theorem cost_nonempty (hN : 1 ≤ N) {C0 : ℝ} (hC0 : 0 < C0) (q : Fin N → ℝ) :
    ({c : ℝ | qmax q < c ∧ Real.log C0 ≤ utility q c}).Nonempty := by
  refine ⟨qmax q + C0, by linarith, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  unfold utility
  rw [Fintype.card_fin, one_div, le_inv_mul_iff₀ hNpos]
  calc
    _ = ∑ _ : Fin N, Real.log C0 := by simp
    _ ≤ _ := sum_le_sum (fun i _ => Real.log_le_log hC0 (by linarith [le_qmax hN q i]))

/-- `U(c) ≤ log C₀ + K` (with `K ≥ 0`, `c > q_max`) gives `c ≤ C(q)·e^K`. -/
theorem le_cost_mul_exp (hN : 1 ≤ N) {C0 : ℝ} (hC0 : 0 < C0) (q : Fin N → ℝ)
    (hq : ∀ j, 0 ≤ q j) {c K : ℝ} (hc : qmax q < c) (hK : 0 ≤ K)
    (hU : utility q c ≤ Real.log C0 + K) : c ≤ cost C0 q * Real.exp K := by
  have h : c * Real.exp (-K) ≤ cost C0 q := by
    apply le_csInf (cost_nonempty hN hC0 q)
    rintro x ⟨hx, hxU⟩
    by_cases hxc : c ≤ x
    · calc c * Real.exp (-K) ≤ c * 1 := by
            gcongr
            · linarith [hq ⟨0, hN⟩, le_qmax hN q ⟨0, hN⟩]
            · exact Real.exp_le_one_iff.mpr (by linarith)
        _ ≤ x := by linarith
    · push Not at hxc
      have hx0 : 0 < x := by linarith [hq ⟨0, hN⟩, le_qmax hN q ⟨0, hN⟩]
      have hg := log_div_le_utility_sub hN q hq hx hxc.le
      have hlog : Real.log (c / x) ≤ K := by linarith
      have : c / x ≤ Real.exp K := by
        rw [← Real.exp_log (div_pos (by linarith) hx0)]; exact Real.exp_le_exp.mpr hlog
      rw [div_le_iff₀ hx0] at this
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
  calc c = c * Real.exp (-K) * Real.exp K := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

/-- `U(c) ≤ log C₀` and `c > q_max` give `c ≤ C(q)`. -/
theorem le_cost (hN : 1 ≤ N) {C0 : ℝ} (hC0 : 0 < C0) (q : Fin N → ℝ)
    (hq : ∀ j, 0 ≤ q j) {c : ℝ} (hc : qmax q < c)
    (hU : utility q c ≤ Real.log C0) : c ≤ cost C0 q := by
  have := le_cost_mul_exp hN hC0 q hq hc le_rfl (by simpa using hU)
  simpa using this

/-- `U(c) ≥ log C₀ − K` (with `K ≥ 0`, `c > q_max`) gives `C(q) ≤ c·e^K`. -/
theorem cost_le_mul_exp (hN : 1 ≤ N) {C0 : ℝ} (q : Fin N → ℝ)
    (hq : ∀ j, 0 ≤ q j) {c K : ℝ} (hc : qmax q < c) (hK : 0 ≤ K)
    (hU : Real.log C0 - K ≤ utility q c) : cost C0 q ≤ c * Real.exp K := by
  have hc0 : 0 < c := by linarith [hq ⟨0, hN⟩, le_qmax hN q ⟨0, hN⟩]
  have hcy : c ≤ c * Real.exp K := le_mul_of_one_le_right hc0.le (Real.one_le_exp hK)
  apply cost_le_of_mem q (lt_of_lt_of_le hc hcy)
  have hg := log_div_le_utility_sub hN q hq hc hcy
  rw [mul_div_cancel_left₀ _ hc0.ne', Real.log_exp] at hg
  linarith

end LogUtilityMarketMaker.Aux

namespace LogUtilityMarketMaker.Aux

variable {N : ℕ}

theorem qmax_realState (hN : 1 ≤ N) (q : Fin N → ℕ) :
    qmax (realState q) = (natQmax q : ℝ) := by
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup univ hne q
  apply le_antisymm
  · exact ciSup_le fun i => by
      simp only [realState, natQmax]; exact_mod_cast Finset.le_sup (mem_univ i)
  · rw [natQmax, hj]
    exact le_ciSup (f := realState q) (Finite.bddAbove_range _) j

theorem le_natQmax (q : Fin N → ℕ) (j : Fin N) : q j ≤ natQmax q :=
  Finset.le_sup (f := q) (mem_univ j)

theorem card_below_add (hN : 1 ≤ N) (q : Fin N → ℕ) :
    (Fintype.card (Below q) : ℝ) + sqmax (realState q) = N := by
  classical
  have h1 : Fintype.card (Below q) = (univ.filter fun j : Fin N => q j < natQmax q).card :=
    Fintype.card_subtype _
  have h2 : sqmax (realState q) = (univ.filter fun j : Fin N => q j = natQmax q).card := by
    unfold sqmax
    congr 1
    ext j
    simp [realState, qmax_realState hN q]
  rw [h1, h2]
  have : (univ.filter fun j : Fin N => q j < natQmax q).card +
      (univ.filter fun j : Fin N => q j = natQmax q).card = N := by
    rw [← Finset.card_union_of_disjoint]
    · have : (univ.filter fun j : Fin N => q j < natQmax q) ∪
          (univ.filter fun j : Fin N => q j = natQmax q) = univ := by
        ext j; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact (le_natQmax q j).lt_or_eq
      rw [this, card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_filter]; intro j _ h h'; omega
  exact_mod_cast this

theorem utility_eq_U1_add_U2 (hN : 1 ≤ N) (q : Fin N → ℕ) (c : ℝ) :
    utility (realState q) c = U1 (realState q) c + U2 (realState q) c := by
  classical
  have hle : ∀ j, realState q j ≤ qmax (realState q) := fun j => by
    rw [qmax_realState hN q]; simp only [realState]; exact_mod_cast le_natQmax q j
  unfold utility U1 U2 sqmax
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => realState q j = qmax (realState q))]
  have hA : ∑ j ∈ univ.filter (fun j => realState q j = qmax (realState q)),
      Real.log (c - realState q j) =
      ((univ.filter (fun j => realState q j = qmax (realState q))).card : ℝ) *
        Real.log (c - qmax (realState q)) := by
    rw [Finset.sum_congr rfl (g := fun _ => Real.log (c - qmax (realState q)))]
    · simp
    · intro j hj; rw [(mem_filter.mp hj).2]
  have hB : univ.filter (fun j => ¬ realState q j = qmax (realState q)) =
      univ.filter (fun j => realState q j < qmax (realState q)) := by
    ext j; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => lt_of_le_of_ne (hle j) h, fun h => h.ne⟩
  rw [hA, hB, mul_add]
  congr 1
  rw [Fintype.card_fin]; ring

/-- `U₂` as `ρ` times the mean over `Below q`. -/
theorem U2_eq (hN : 1 ≤ N) (q : Fin N → ℕ) (c : ℝ) :
    U2 (realState q) c = (1 / (N : ℝ)) * ∑ b : Below q, Real.log (c - (q b.1 : ℝ)) := by
  classical
  unfold U2
  rw [Fintype.card_fin]
  congr 1
  apply Finset.sum_subtype
  intro j
  simp [realState, qmax_realState hN q]

end LogUtilityMarketMaker.Aux

namespace LogUtilityMarketMaker.Aux

theorem alg2State_congr (C0 ε Q : ℝ) (u u' : ℕ → ℝ → ℝ) (k : ℕ)
    (h : ∀ j < k, u j = u' j) : alg2State C0 ε Q u k = alg2State C0 ε Q u' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [alg2State]
    rw [ih (fun j hj => h j (by omega))]
    cases alg2State C0 ε Q u' k <;> simp only [alg2Step, h k (by omega)]

/-- Bracket bounds: every active bracket satisfies `max{Q,C₀} ≤ a ≤ b ≤ C₀ + Q`. -/
theorem bracket_bounds {C0 ε Q : ℝ} (hC0 : 0 < C0) (hQ : 0 ≤ Q) (u : ℕ → ℝ → ℝ) (k : ℕ)
    {a b : ℝ} (h : alg2State C0 ε Q u k = .active a b) :
    max Q C0 ≤ a ∧ a ≤ b ∧ b ≤ C0 + Q := by
  induction k generalizing a b with
  | zero =>
    simp only [alg2State, Alg2State.active.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨le_rfl, ?_, le_rfl⟩
    exact max_le (by linarith) (by linarith)
  | succ k ih =>
    simp only [alg2State] at h
    cases hs : alg2State C0 ε Q u k with
    | broke c => rw [hs, alg2Step] at h; cases h
    | active l r =>
      obtain ⟨h1, h2, h3⟩ := ih hs
      rw [hs, alg2Step] at h
      split_ifs at h with e1 e2 e3 <;>
        simp only [Alg2State.active.injEq, reduceCtorEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [le_max_left Q C0]

/-- Lemma 3.2's invariant (proof of the accepted Lemma 3.2 submission): in an executed round
`k`, `0 < a` and `2^k (b − a) ≤ a`. -/
theorem exec_invariant {C0 ε Q : ℝ} (hC0 : 0 < C0) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (u : ℕ → ℝ → ℝ) (k : ℕ) (a b : ℝ) (h : alg2State C0 ε Q u k = .active a b)
    (hr : Real.exp ε < b / a) : 0 < a ∧ 2 ^ k * (b - a) ≤ a := by
  induction k generalizing a b with
  | zero =>
    rw [alg2State] at h
    cases h
    have hl := le_max_left Q C0
    have hu := le_max_right Q C0
    rw [pow_zero, one_mul]
    exact ⟨hC0.trans_le hu, by linarith⟩
  | succ k ih =>
    rw [alg2State] at h
    cases hs : alg2State C0 ε Q u k with
    | broke c => rw [hs, alg2Step] at h; contradiction
    | active l r =>
      rw [hs, alg2Step] at h
      split at h
      · rename_i run
        obtain ⟨hl, hb⟩ := ih l r hs run
        have hlu : l < r := by
          have h₁ := (lt_div_iff₀ hl).mp run
          have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε) hl.le
          nlinarith [mul_pos hε hl]
        split at h
        · cases h; rw [pow_succ]; exact ⟨hl, by linarith⟩
        · split at h
          · cases h; rw [pow_succ]; constructor <;> linarith
          · contradiction
      · cases h; contradiction

/-- Lemma 3.2 (accepted proof, reproduced): executed rounds satisfy `k < T`. -/
theorem exec_lt_T {C0 ε Q : ℝ} (hC0 : 0 < C0) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (u : ℕ → ℝ → ℝ) (k : ℕ) (a b : ℝ) (h : alg2State C0 ε Q u k = .active a b)
    (hr : Real.exp ε < b / a) : k < roundsT ε := by
  obtain ⟨ha, hw⟩ := exec_invariant hC0 hQ hε u k a b h hr
  have hgap : ε * a < b - a := by
    linarith [(lt_div_iff₀ ha).mp hr, mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε) ha.le]
  rw [roundsT, Nat.lt_ceil, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity),
    Real.rpow_natCast, lt_div_iff₀ hε]
  apply lt_of_mul_lt_mul_right _ ha.le
  rw [mul_assoc, one_mul]
  exact (mul_lt_mul_of_pos_left hgap (by positivity : (0:ℝ) < 2^k)).trans_le hw

/-- A `Break` state comes from a round in which the break branch was taken. -/
theorem broke_origin {C0 ε Q : ℝ} (u : ℕ → ℝ → ℝ) (k : ℕ) {c : ℝ}
    (h : alg2State C0 ε Q u k = .broke c) :
    ∃ j < k, ∃ a b, alg2State C0 ε Q u j = .active a b ∧ Real.exp ε < b / a ∧
      c = (a + b) / 2 ∧ ¬ (Real.log C0 + ε < u j ((a + b) / 2)) ∧
      ¬ (u j ((a + b) / 2) ≤ Real.log C0 - ε) := by
  induction k with
  | zero => simp [alg2State] at h
  | succ k ih =>
    simp only [alg2State] at h
    cases hs : alg2State C0 ε Q u k with
    | broke c' =>
      rw [hs, alg2Step] at h
      cases h
      obtain ⟨j, hj, rest⟩ := ih hs
      exact ⟨j, by omega, rest⟩
    | active l r =>
      rw [hs, alg2Step] at h
      split_ifs at h with e1 e2 e3 <;> simp only [reduceCtorEq, Alg2State.broke.injEq] at h
      exact ⟨k, by omega, l, r, hs, e1, h.symm, e2, e3⟩


theorem exec_pos_lt {C0 ε Q : ℝ} (hC0 : 0 < C0) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (u : ℕ → ℝ → ℝ) (k : ℕ) {a b : ℝ} (h : alg2State C0 ε Q u k = .active a b)
    (hr : Real.exp ε < b / a) : 0 < a ∧ a < b := by
  obtain ⟨h1, -, -⟩ := bracket_bounds hC0 hQ u k h
  have ha : 0 < a := lt_of_lt_of_le hC0 (le_trans (le_max_right _ _) h1)
  refine ⟨ha, ?_⟩
  have h₁ := (lt_div_iff₀ ha).mp hr
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ε) ha.le
  nlinarith [mul_pos hε ha]

theorem exp_le_one_add_four_mul {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Real.exp ε ≤ 1 + 4 * ε := by
  have := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  nlinarith

/-- The deterministic core of Theorem 3.4 (abstract form). -/
theorem output_bound {C0 ε Q C : ℝ} (U : ℝ → ℝ) (u : ℕ → ℝ → ℝ) (θ : ℕ → ℝ)
    (hC0 : 0 < C0) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hC : max Q C0 ≤ C ∧ C ≤ C0 + Q)
    (hS1 : ∀ c, Q < c → Real.log C0 < U c → C ≤ c)
    (hS2 : ∀ c, Q < c → U c ≤ Real.log C0 → c ≤ C)
    (hL4 : ∀ c K, Q < c → 0 ≤ K → U c ≤ Real.log C0 + K → c ≤ C * Real.exp K)
    (hL5 : ∀ c K, Q < c → 0 ≤ K → Real.log C0 - K ≤ U c → C ≤ c * Real.exp K)
    (hθ0 : ∀ k, 0 ≤ θ k) (hθ1 : ∀ k, θ k ≤ 1)
    (hθ : ∀ k, 1 ≤ 4 * ε * 2 ^ k ∨ Real.exp ((1 + θ k) * ε) ≤ 1 + 2 * ε)
    (hgood : ∀ k a b, alg2State C0 ε Q u k = .active a b → Real.exp ε < b / a →
      (C < (a + b) / 2 → U ((a + b) / 2) - θ k * ε ≤ u k ((a + b) / 2)) ∧
      ((a + b) / 2 < C → u k ((a + b) / 2) ≤ U ((a + b) / 2) + θ k * ε)) :
    C / (1 + 2 * ε) ≤ alg2Output C0 ε Q u ∧ alg2Output C0 ε Q u ≤ C * (1 + 2 * ε) := by
  -- containment
  have contain : ∀ k a b, alg2State C0 ε Q u k = .active a b → a ≤ C ∧ C ≤ b := by
    intro k
    induction k with
    | zero =>
      intro a b h
      simp only [alg2State, Alg2State.active.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hC
    | succ k ih =>
      intro a b h
      simp only [alg2State] at h
      cases hs : alg2State C0 ε Q u k with
      | broke c => rw [hs, alg2Step] at h; cases h
      | active l r =>
        obtain ⟨hlC, hCr⟩ := ih l r hs
        rw [hs, alg2Step] at h
        split_ifs at h with e1 e2 e3 <;>
          simp only [Alg2State.active.injEq, reduceCtorEq] at h
        · obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hl0, hlr⟩ := exec_pos_lt hC0 hQ hε u k hs e1
          have hQl := le_trans (le_max_left _ _) (bracket_bounds hC0 hQ u k hs).1
          refine ⟨hlC, ?_⟩
          by_contra hc; push Not at hc
          have := (hgood k l r hs e1).2 hc
          exact absurd (hS1 ((l + r) / 2) (by linarith) (by nlinarith [hθ1 k, hθ0 k])) (by linarith)
        · obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hl0, hlr⟩ := exec_pos_lt hC0 hQ hε u k hs e1
          have hQl := le_trans (le_max_left _ _) (bracket_bounds hC0 hQ u k hs).1
          refine ⟨?_, hCr⟩
          by_contra hc; push Not at hc
          have := (hgood k l r hs e1).1 hc
          exact absurd (hS2 ((l + r) / 2) (by linarith) (by nlinarith [hθ1 k, hθ0 k])) (by linarith)
        · obtain ⟨rfl, rfl⟩ := h; exact ⟨hlC, hCr⟩
  have hpos : 0 < 1 + 2 * ε := by linarith
  suffices H : C ≤ alg2Output C0 ε Q u * (1 + 2 * ε) ∧ alg2Output C0 ε Q u ≤ C * (1 + 2 * ε) by
    exact ⟨(div_le_iff₀ hpos).mpr H.1, H.2⟩
  unfold alg2Output
  cases hT : alg2State C0 ε Q u (roundsT ε) with
  | active a b =>
    simp only [Alg2State.output]
    have hnr : ¬ Real.exp ε < b / a := fun hr =>
      lt_irrefl _ (exec_lt_T hC0 hQ hε u _ a b hT hr)
    push Not at hnr
    obtain ⟨hab1, hab2, hab3⟩ := bracket_bounds hC0 hQ u _ hT
    obtain ⟨haC, hCb⟩ := contain _ a b hT
    have ha : 0 < a := lt_of_lt_of_le hC0 (le_trans (le_max_right _ _) hab1)
    have hb4 : b ≤ a * (1 + 4 * ε) := by
      rcases le_or_gt (1 / 4) ε with he | he
      · have : b ≤ 2 * a := by linarith [le_max_left Q C0, le_max_right Q C0]
        nlinarith
      · have := exp_le_one_add_four_mul hε.le (by linarith)
        have := (div_le_iff₀ ha).mp hnr
        nlinarith
    constructor <;> nlinarith
  | broke c =>
    simp only [Alg2State.output]
    obtain ⟨j, -, a, b, hs, hr, rfl, hn1, hn2⟩ := broke_origin u _ hT
    push Not at hn1 hn2
    obtain ⟨haC, hCb⟩ := contain j a b hs
    obtain ⟨ha, hab⟩ := exec_pos_lt hC0 hQ hε u j hs hr
    obtain ⟨-, hw⟩ := exec_invariant hC0 hQ hε u j a b hs hr
    have hQa := le_trans (le_max_left _ _) (bracket_bounds hC0 hQ u j hs).1
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    rcases hθ j with hj | hj
    · -- bracket argument: (b - a) ≤ a / 2^j ≤ 4 ε a
      have hba : b - a ≤ 4 * ε * a := by
        have : (b - a) * 1 ≤ (b - a) * (4 * ε * 2 ^ j) :=
          mul_le_mul_of_nonneg_left hj (by linarith)
        nlinarith
      constructor <;> nlinarith
    · have hK : 0 ≤ (1 + θ j) * ε := by nlinarith [hθ0 j]
      have hQc : Q < (a + b) / 2 := by linarith
      have hC0' : 0 < C := by linarith [le_max_right Q C0, hC.1]
      rcases lt_trichotomy C ((a + b) / 2) with hc | hc | hc
      · have := (hgood j a b hs hr).1 hc
        have h4 := hL4 _ _ hQc hK (by nlinarith)
        constructor
        · nlinarith
        · calc (a + b) / 2 ≤ C * Real.exp ((1 + θ j) * ε) := h4
            _ ≤ C * (1 + 2 * ε) := by gcongr
      · rw [← hc]; constructor <;> nlinarith
      · have := (hgood j a b hs hr).2 hc
        have h5 := hL5 _ _ hQc hK (by nlinarith)
        constructor
        · calc C ≤ (a + b) / 2 * Real.exp ((1 + θ j) * ε) := h5
            _ ≤ (a + b) / 2 * (1 + 2 * ε) := by gcongr; linarith
        · nlinarith

end LogUtilityMarketMaker.Aux

namespace LogUtilityMarketMaker.Aux

theorem one_le_mul_two_pow_T {ε : ℝ} (hε : 0 < ε) : 1 ≤ ε * 2 ^ roundsT ε := by
  have h := Nat.le_ceil (Real.logb 2 (1 / ε))
  rw [← roundsT] at h
  have h2 : 1 / ε ≤ 2 ^ roundsT ε := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h
  rw [div_le_iff₀ hε] at h2; linarith

theorem mul_two_pow_T_lt {ε : ℝ} (hε : 0 < ε) (hT : 1 ≤ roundsT ε) :
    ε * 2 ^ roundsT ε < 2 := by
  have hx : 0 < Real.logb 2 (1 / ε) := by
    by_contra h; push Not at h
    have : roundsT ε = 0 := Nat.ceil_eq_zero.mpr h
    omega
  have h := Nat.ceil_lt_add_one hx.le
  rw [← roundsT] at h
  have h1 : ((roundsT ε : ℝ) - 1) < Real.logb 2 (1 / ε) := by linarith
  have h2 : (2 : ℝ) ^ ((roundsT ε : ℝ) - 1) < 1 / ε :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mp h1
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one, lt_div_iff₀ hε] at h2
  linarith

/-- The per-`T` accuracy factor used in the rounds `k + 2 < T`. -/
noncomputable def thetaT (T : ℕ) : ℝ :=
  if T = 3 then 3 / 5 else if T = 4 then 3 / 4 else 1 - 6 / 2 ^ T

theorem exp_bound4 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * (5 / 96) := by
  have := Real.exp_bound' h0 h1 (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

theorem six_mul_le_two_pow (T : ℕ) (hT : 5 ≤ T) : 6 * T ≤ 2 ^ T := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

theorem four_mul_le_two_pow (T : ℕ) (hT : 3 ≤ T) : 4 * T ≤ 2 ^ T + 6 := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega

theorem thetaT_props {ε : ℝ} (T : ℕ) (hT : 3 ≤ T) (hε : 0 < ε) (hεT : ε * 2 ^ T < 2) :
    0 ≤ thetaT T ∧ thetaT T ≤ 1 ∧ (T : ℝ) - 2 ≤ T * thetaT T ^ 2 ∧
      Real.exp ((1 + thetaT T) * ε) ≤ 1 + 2 * ε := by
  unfold thetaT
  by_cases h3 : T = 3
  · subst h3
    simp only [if_true]
    norm_num at hεT ⊢
    have hb := exp_bound4 (y := 8 / 5 * ε) (by positivity) (by linarith)
    refine le_trans (by ring_nf; ring_nf at hb; exact hb) ?_
    nlinarith [sq_nonneg ε, mul_pos hε hε, pow_pos hε 3, pow_pos hε 4]
  by_cases h4 : T = 4
  · subst h4
    simp only [if_false, if_true]
    norm_num at hεT ⊢
    have hb := exp_bound4 (y := 7 / 4 * ε) (by positivity) (by linarith)
    refine le_trans (by ring_nf; ring_nf at hb; exact hb) ?_
    nlinarith [sq_nonneg ε, mul_pos hε hε, pow_pos hε 3, pow_pos hε 4]
  simp only [h3, h4, if_false]
  have hT5 : 5 ≤ T := by omega
  have h6 := six_mul_le_two_pow T hT5
  have h6r : (6 : ℝ) * T ≤ 2 ^ T := by exact_mod_cast h6
  have h2T : (0 : ℝ) < 2 ^ T := by positivity
  have hT5r : (5 : ℝ) ≤ T := by exact_mod_cast hT5
  set h := (6 : ℝ) / 2 ^ T with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h * T ≤ 1 := by rw [hh, div_mul_eq_mul_div, div_le_one h2T]; linarith
  have hεh : 3 * ε < h := by
    rw [hh, lt_div_iff₀ h2T]; linarith
  have hhsmall : h ≤ 1 / 5 := by
    have : h * 5 ≤ h * T := by gcongr
    linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have : (T : ℝ) * (1 - h) ^ 2 = T - 2 * (h * T) + h * (h * T) := by ring
    rw [this]; nlinarith
  · have hy0 : 0 ≤ (1 + (1 - h)) * ε := by nlinarith
    have hb := exp_bound4 hy0 (by nlinarith)
    refine le_trans hb ?_
    set y := (1 + (1 - h)) * ε with hy
    have hy2 : y ≤ 2 * ε := by nlinarith
    have hε1 : ε ≤ 1 / 15 := by linarith
    have hyy : y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * (5 / 96) ≤ 21 / 10 * ε ^ 2 := by
      have hy3 : y ^ 3 ≤ (2 * ε) ^ 2 * (2 / 15) := by
        have : y ^ 3 = y ^ 2 * y := by ring
        rw [this]; gcongr <;> linarith
      have hy4 : y ^ 4 ≤ (2 * ε) ^ 2 * (2 / 15) ^ 2 := by
        have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
        rw [this]; gcongr
        nlinarith
      have hy22 : y ^ 2 ≤ (2 * ε) ^ 2 := by gcongr
      nlinarith
    have : y = 2 * ε - h * ε := by rw [hy]; ring
    nlinarith

/-- Failure-probability sum: `Σ_{k<T} (k+2<T ? u^{T−2} : u^T) ≤ 2u` for `0 ≤ u ≤ 1/2`. -/
theorem fail_sum_le (T : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    ∑ k ∈ range T, (if k + 2 < T then u ^ (T - 2) else u ^ T) ≤ 2 * u := by
  rcases Nat.lt_or_ge T 3 with hT | hT
  · interval_cases T
    · simp; linarith
    · simp
      linarith
    · simp [Finset.sum_range_succ]; nlinarith
  · obtain ⟨n, rfl⟩ : ∃ n, T = n + 3 := ⟨T - 3, by omega⟩
    have hsplit : ∑ k ∈ range (n + 3), (if k + 2 < n + 3 then u ^ (n + 3 - 2) else u ^ (n + 3))
        = (n + 1) * u ^ (n + 1) + 2 * u ^ (n + 3) := by
      rw [show n + 3 = (n + 1) + 2 by ring, Finset.sum_range_add]
      rw [Finset.sum_congr rfl (g := fun _ => u ^ (n + 1))]
      · simp [Finset.sum_range_succ]; ring
      · intro k hk; simp at hk; rw [if_pos (by omega)]; congr 1
    rw [hsplit]
    have hun : u ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ hu0 hu n
    have key : ((n : ℝ) + 1) * (1 / 2) ^ n + 2 * (1 / 2) ^ (n + 2) ≤ 2 := by
      have h4 := four_mul_le_two_pow (n + 3) (by omega)
      have h4r : (4 : ℝ) * (n + 3) ≤ 2 ^ (n + 3) + 6 := by exact_mod_cast h4
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      rw [pow_add, one_div_pow, one_div_pow]
      rw [pow_add] at h4r
      field_simp
      nlinarith
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    calc ((n : ℝ) + 1) * u ^ (n + 1) + 2 * u ^ (n + 3)
        = u * (((n : ℝ) + 1) * u ^ n + 2 * (u ^ n * u ^ 2)) := by ring
      _ ≤ u * (((n : ℝ) + 1) * (1 / 2) ^ n + 2 * ((1 / 2) ^ n * (1 / 4))) := by
          gcongr
      _ = u * (((n : ℝ) + 1) * (1 / 2) ^ n + 2 * (1 / 2) ^ (n + 2)) := by ring
      _ ≤ u * 2 := by gcongr
      _ = 2 * u := by ring

end LogUtilityMarketMaker.Aux

namespace LogUtilityMarketMaker.Aux

open Finset

/-- Double counting over one block of a product sample space. -/
theorem card_filter_mul_card {T : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (P : (Fin T → X) → Prop) [DecidablePred P] (k : Fin T) :
    ((univ.filter P).card : ℝ) * Fintype.card X =
      ∑ ω : Fin T → X, ((univ.filter fun x : X => P (Function.update ω k x)).card : ℝ) := by
  let e : (Fin T → X) × X ≃ (Fin T → X) × X :=
    { toFun := fun p => (Function.update p.1 k p.2, p.1 k)
      invFun := fun p => (Function.update p.1 k p.2, p.1 k)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have h1 : ∑ ω : Fin T → X, ((univ.filter fun x : X => P (Function.update ω k x)).card : ℝ) =
      ∑ p : (Fin T → X) × X, (if P (e p).1 then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_boole]
    rfl
  have h2 : ∑ p : (Fin T → X) × X, (if P (e p).1 then (1 : ℝ) else 0) =
      ∑ p : (Fin T → X) × X, (if P p.1 then (1 : ℝ) else 0) :=
    Fintype.sum_equiv e (fun p => if P (e p).1 then (1 : ℝ) else 0)
        (fun p => if P p.1 then (1 : ℝ) else 0) (fun p => rfl)
  rw [h1, h2, Fintype.sum_prod_type]
  have h3 : ∀ x : Fin T → X, (∑ _y : X, (if P x then (1 : ℝ) else 0)) =
      (if P x then (1 : ℝ) else 0) * Fintype.card X := by
    intro x; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  simp only [h3]
  rw [← Finset.sum_mul, Finset.sum_boole]

end LogUtilityMarketMaker.Aux

namespace LogUtilityMarketMaker.Aux

open Finset

/-- Proposition 3.1 (proof of the accepted submission, reproduced). -/
theorem prop31 (N : ℕ) (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℝ)
    (hq : ∀ j, 0 ≤ q j) :
    max C0 (qmax q) ≤ cost C0 q ∧ cost C0 q ≤ qmax q + C0 := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hmax (i : Fin N) : q i ≤ qmax q := le_ciSup (Finite.bddAbove_range q) i
  let S := {c : ℝ | qmax q < c ∧ Real.log C0 ≤ utility q c}
  have card : (0:ℝ) < N := by exact_mod_cast hN
  have mem : qmax q + C0 ∈ S := by
    refine ⟨by linarith, ?_⟩
    unfold utility
    rw [Fintype.card_fin, one_div, le_inv_mul_iff₀ card]
    calc
      _ = ∑ _ : Fin N, Real.log C0 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => Real.log_le_log hC0 (by linarith [hmax i]))
  have low (c : ℝ) (hc : c ∈ S) : max C0 (qmax q) ≤ c := by
    refine max_le ?_ hc.1.le
    by_contra! lt
    have slt : ∑ i : Fin N, Real.log (c - q i) < ∑ _ : Fin N, Real.log C0 := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro i _
      exact Real.log_lt_log (sub_pos.mpr ((hmax i).trans_lt hc.1)) (by linarith [hq i])
    have h := hc.2
    unfold utility at h
    rw [Fintype.card_fin, one_div, le_inv_mul_iff₀ card] at h
    exact (not_lt_of_ge h) (by simpa using slt)
  exact ⟨le_csInf ⟨_, mem⟩ low, csInf_le ⟨_, fun x hx => low x hx⟩ mem⟩

variable {N : ℕ}

/-- Hoeffding for Algorithm 3's estimate, lower tail. -/
theorem est_lower (hN : 1 ≤ N) (q : Fin N → ℕ) [Nonempty (Below q)] (c L : ℝ) (hL : 0 < L)
    (hf : ∀ b : Below q, 0 ≤ Real.log (c - q b.1) ∧ Real.log (c - q b.1) ≤ 0 + L)
    (d : ℕ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    (((univ : Finset (Fin d → Below q)).filter
        (fun x => estimateU2 q d x c < U2 (realState q) c - t)).card : ℝ) ≤
      (Fintype.card (Below q) : ℝ) ^ d * Real.exp (-(2 * (d * t) ^ 2 / (d * L ^ 2))) := by
  refine le_trans ?_ (CountingHoeffding.card_lower_tail (fun b : Below q =>
    Real.log (c - q b.1)) 0 L hL hf d hd (d * t) (by positivity))
  gcongr 1
  refine Finset.card_le_card fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  have hn : (0 : ℝ) < Fintype.card (Below q) := by exact_mod_cast Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcb := card_below_add hN q
  have hs0 : (0 : ℝ) ≤ sqmax (realState q) := by positivity
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  unfold estimateU2 at hx
  rw [if_neg hd.ne', U2_eq hN q] at hx
  set n : ℝ := (Fintype.card (Below q) : ℝ)
  set S := ∑ r, Real.log (c - (q (x r).1 : ℝ))
  set F := ∑ b : Below q, Real.log (c - (q b.1 : ℝ))
  have hNs : (N : ℝ) - sqmax (realState q) = n := by linarith
  rw [hNs] at hx
  -- hx : n / N * (1 / d * S) < 1 / N * F - t
  have h1 : n * S < d * F - d * N * t := by
    have := mul_lt_mul_of_pos_right hx (mul_pos hNr hdr)
    field_simp at this
    linarith
  have h2 : S ≤ d * (F / n) - d * t := by
    rw [mul_div_assoc', le_sub_iff_add_le, le_div_iff₀ hn] at *
    nlinarith [mul_nonneg hdr.le ht, mul_nonneg (mul_nonneg hdr.le ht) hs0]
  exact h2

/-- Hoeffding for Algorithm 3's estimate, upper tail. -/
theorem est_upper (hN : 1 ≤ N) (q : Fin N → ℕ) [Nonempty (Below q)] (c L : ℝ) (hL : 0 < L)
    (hf : ∀ b : Below q, 0 ≤ Real.log (c - q b.1) ∧ Real.log (c - q b.1) ≤ 0 + L)
    (d : ℕ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    (((univ : Finset (Fin d → Below q)).filter
        (fun x => U2 (realState q) c + t < estimateU2 q d x c)).card : ℝ) ≤
      (Fintype.card (Below q) : ℝ) ^ d * Real.exp (-(2 * (d * t) ^ 2 / (d * L ^ 2))) := by
  refine le_trans ?_ (CountingHoeffding.card_upper_tail (fun b : Below q =>
    Real.log (c - q b.1)) 0 L hL hf d hd (d * t) (by positivity))
  gcongr 1
  refine Finset.card_le_card fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  have hn : (0 : ℝ) < Fintype.card (Below q) := by exact_mod_cast Fintype.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcb := card_below_add hN q
  have hs0 : (0 : ℝ) ≤ sqmax (realState q) := by positivity
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  unfold estimateU2 at hx
  rw [if_neg hd.ne', U2_eq hN q] at hx
  set n : ℝ := (Fintype.card (Below q) : ℝ)
  set S := ∑ r, Real.log (c - (q (x r).1 : ℝ))
  set F := ∑ b : Below q, Real.log (c - (q b.1 : ℝ))
  have hNs : (N : ℝ) - sqmax (realState q) = n := by linarith
  rw [hNs] at hx
  have h1 : d * F + d * N * t < n * S := by
    have := mul_lt_mul_of_pos_right hx (mul_pos hNr hdr)
    field_simp at this
    linarith
  have h2 : d * (F / n) + d * t ≤ S := by
    rw [mul_div_assoc', div_add' _ _ _ hn.ne', div_le_iff₀ hn]
    nlinarith [mul_nonneg hdr.le ht, mul_nonneg (mul_nonneg hdr.le ht) hs0]
  exact h2

end LogUtilityMarketMaker.Aux

namespace LogUtilityMarketMaker.Aux

open Finset

variable {N : ℕ}

theorem exp_neg_mul_nat {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Real.exp (-(Real.log (2 / δ) * n)) = (δ / 2) ^ n := by
  rw [← Real.exp_log (show 0 < δ / 2 by positivity), ← Real.exp_nat_mul]
  congr 1
  rw [show δ / 2 = (2 / δ)⁻¹ by rw [inv_div], Real.log_inv]; ring

theorem sampleArray_nonempty (C0 ε δ : ℝ) (q : Fin N → ℕ) :
    Nonempty (SampleArray C0 ε δ q) := by
  by_cases hB : Nonempty (Below q)
  · exact ⟨fun _ _ => Classical.choice hB⟩
  · have hc : Fintype.card (Below q) = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hB)
    have hd : drawCount C0 ε δ q = 0 := by simp [drawCount, hc]
    exact ⟨fun _ i => absurd i.2 (by have := hd; omega)⟩


/-- The bad event of round `k`: the round is executed at the midpoint `c` and the estimate errs
by more than `θ k · ε` in the direction that could mislead the search. -/
def BadRound (C0 ε δ : ℝ) (q : Fin N → ℕ) (Q C : ℝ) (U : ℝ → ℝ) (θ : ℕ → ℝ) (k : ℕ)
    (ω : SampleArray C0 ε δ q) : Prop :=
  ∃ a b, alg2State C0 ε Q (sampledEstimate C0 ε δ q ω) k = .active a b ∧
    Real.exp ε < b / a ∧
    ((C < (a + b) / 2 ∧
        sampledEstimate C0 ε δ q ω k ((a + b) / 2) < U ((a + b) / 2) - θ k * ε) ∨
      ((a + b) / 2 < C ∧
        U ((a + b) / 2) + θ k * ε < sampledEstimate C0 ε δ q ω k ((a + b) / 2)))

/-- The accuracy factors: `thetaT T` in the rounds `k + 2 < T`, `1` in the last two rounds. -/
noncomputable def thetaSeq (ε : ℝ) (k : ℕ) : ℝ :=
  if k + 2 < roundsT ε then thetaT (roundsT ε) else 1

theorem thetaSeq_facts {ε : ℝ} (hε : 0 < ε) (k : ℕ) : 0 ≤ thetaSeq ε k ∧ thetaSeq ε k ≤ 1 ∧
    (1 ≤ 4 * ε * 2 ^ k ∨ Real.exp ((1 + thetaSeq ε k) * ε) ≤ 1 + 2 * ε) := by
  set T := roundsT ε with hTdef
  by_cases hk : k + 2 < T
  · have hT3 : 3 ≤ T := by omega
    obtain ⟨a1, a2, -, a4⟩ := thetaT_props T hT3 hε (mul_two_pow_T_lt hε (by omega))
    simp only [thetaSeq, ← hTdef, if_pos hk]
    exact ⟨a1, a2, Or.inr a4⟩
  · simp only [thetaSeq, ← hTdef, if_neg hk]
    refine ⟨by norm_num, le_rfl, Or.inl ?_⟩
    have h1 := one_le_mul_two_pow_T hε
    have h2 : (2 : ℝ) ^ T ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at h2
    nlinarith

/-- Step A: off the bad events, Algorithm 2's output is within the factor `1 + 2ε`. -/
theorem stepA (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (ω : SampleArray C0 ε δ q)
    (hω : ∀ k < roundsT ε, ¬ BadRound C0 ε δ q (natQmax q : ℝ) (cost C0 (realState q))
      (utility (realState q)) (thetaSeq ε) k ω) :
    cost C0 (realState q) / (1 + 2 * ε) ≤ randomOutput C0 ε δ q ω ∧
      randomOutput C0 ε δ q ω ≤ cost C0 (realState q) * (1 + 2 * ε) := by
  set Q : ℝ := (natQmax q : ℝ) with hQdef
  set C := cost C0 (realState q) with hCdef
  set U := utility (realState q) with hUdef
  have hQ : 0 ≤ Q := by positivity
  have hqmax : qmax (realState q) = Q := qmax_realState hN q
  have hq0 : ∀ j, 0 ≤ realState q j := fun j => by simp [realState]
  have hC := prop31 N hN C0 hC0 (realState q) hq0
  rw [hqmax] at hC
  refine output_bound U (sampledEstimate C0 ε δ q ω) (thetaSeq ε) hC0 hQ hε
    ⟨by rw [max_comm]; exact hC.1, by linarith [hC.2]⟩ ?_ ?_ ?_ ?_
    (fun k => (thetaSeq_facts hε k).1) (fun k => (thetaSeq_facts hε k).2.1)
    (fun k => (thetaSeq_facts hε k).2.2) ?_
  · intro c hc hU
    exact cost_le_of_mem (realState q) (by rw [hqmax]; exact hc) hU.le
  · intro c hc hU
    exact le_cost hN hC0 (realState q) hq0 (by rw [hqmax]; exact hc) hU
  · intro c K hc hK hU
    exact le_cost_mul_exp hN hC0 (realState q) hq0 (by rw [hqmax]; exact hc) hK hU
  · intro c K hc hK hU
    exact cost_le_mul_exp hN (realState q) hq0 (by rw [hqmax]; exact hc) hK hU
  · intro k a b hs hr
    have hkT := exec_lt_T hC0 hQ hε _ k a b hs hr
    have hnb := hω k hkT
    constructor
    · intro hc
      by_contra hcon; push Not at hcon
      exact hnb ⟨a, b, hs, hr, Or.inl ⟨hc, hcon⟩⟩
    · intro hc
      by_contra hcon; push Not at hcon
      exact hnb ⟨a, b, hs, hr, Or.inr ⟨hc, hcon⟩⟩

open Classical in
/-- Step B: the bad event of an executed round has probability at most `e^{−ℓ T θ_k²}`. -/
theorem stepB (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (θ : ℕ → ℝ) (hθ0 : ∀ k, 0 ≤ θ k) (k : ℕ)
    (hk : k < roundsT ε) :
    (((univ : Finset (SampleArray C0 ε δ q)).filter
        (BadRound C0 ε δ q (natQmax q : ℝ) (cost C0 (realState q)) (utility (realState q))
          θ k)).card : ℝ) ≤
      Real.exp (-(Real.log (2 / δ) * roundsT ε * θ k ^ 2)) *
        Fintype.card (SampleArray C0 ε δ q) := by
  have hΩne := sampleArray_nonempty C0 ε δ q
  set T := roundsT ε with hTdef
  set Q : ℝ := (natQmax q : ℝ) with hQdef
  set C := cost C0 (realState q) with hCdef
  set U := utility (realState q) with hUdef
  set ℓ := Real.log (2 / δ) with hℓdef
  set Bad := BadRound C0 ε δ q Q C U θ with hBaddef
  have hℓ : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hQ : 0 ≤ Q := by positivity
  have hθfacts : ∀ k, 0 ≤ θ k := hθ0
  set kk : Fin T := ⟨k, hk⟩ with hkk
  set d := drawCount C0 ε δ q with hddef
  have hXne : Nonempty (Fin d → Below q) := ⟨(Classical.choice hΩne) kk⟩
  have hX : (0 : ℝ) < Fintype.card (Fin d → Below q) := by exact_mod_cast Fintype.card_pos
  have hdc := card_filter_mul_card (Bad k) kk
  have hpos : 0 ≤ Real.exp (-(ℓ * T * θ k ^ 2)) * Fintype.card (Fin d → Below q) := by
    positivity
  have hper : ∀ ω : SampleArray C0 ε δ q,
      (((univ : Finset (Fin d → Below q)).filter
          fun x => Bad k (Function.update ω kk x)).card : ℝ) ≤
        Real.exp (-(ℓ * T * θ k ^ 2)) * Fintype.card (Fin d → Below q) := by
    intro ω
    have hstate : ∀ x : Fin d → Below q,
        alg2State C0 ε Q (sampledEstimate C0 ε δ q (Function.update ω kk x)) k
          = alg2State C0 ε Q (sampledEstimate C0 ε δ q ω) k := by
      intro x
      apply alg2State_congr
      intro j hj
      funext c
      simp only [sampledEstimate, sampledU2]
      split_ifs with h
      · rw [Function.update_of_ne]
        intro heq; have := congrArg Fin.val heq; simp [kk] at this; omega
      · rfl
    have hsamp : ∀ (x : Fin d → Below q) c,
        sampledEstimate C0 ε δ q (Function.update ω kk x) k c
          = U1 (realState q) c + estimateU2 q d x c := by
      intro x c
      simp only [sampledEstimate, sampledU2]
      rw [dif_pos (show k < roundsT ε from hk), hkk, Function.update_self]
    have hUdec : ∀ c, U c = U1 (realState q) c + U2 (realState q) c :=
      fun c => utility_eq_U1_add_U2 hN q c
    cases hs : alg2State C0 ε Q (sampledEstimate C0 ε δ q ω) k with
    | broke c =>
      have : (univ : Finset (Fin d → Below q)).filter
          (fun x => Bad k (Function.update ω kk x)) = ∅ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨a, b, h, -⟩; rw [hstate, hs] at h; cases h
      rw [this]; simpa using hpos
    | active a b =>
      by_cases hr : Real.exp ε < b / a
      swap
      · have : (univ : Finset (Fin d → Below q)).filter
            (fun x => Bad k (Function.update ω kk x)) = ∅ := by
          ext x
          simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨a', b', h, hr', -⟩
          rw [hstate, hs] at h
          simp only [Alg2State.active.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hr hr'
        rw [this]; simpa using hpos
      set c := (a + b) / 2 with hcdef
      have hBad : ∀ x : Fin d → Below q, Bad k (Function.update ω kk x) →
          ((C < c ∧ estimateU2 q d x c < U2 (realState q) c - θ k * ε) ∨
           (c < C ∧ U2 (realState q) c + θ k * ε < estimateU2 q d x c)) := by
        intro x hx
        obtain ⟨a', b', h, -, hor⟩ := hx
        rw [hstate, hs] at h
        simp only [Alg2State.active.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hsamp, hUdec] at hor
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h1, by linarith⟩
        · right; exact ⟨h1, by linarith⟩
      have hθk0 : 0 ≤ θ k * ε := mul_nonneg (hθfacts k) hε.le
      by_cases hB : Nonempty (Below q)
      · have hcardB : Fintype.card (Below q) ≠ 0 := Fintype.card_ne_zero
        have hdeq : d = sampleSize C0 ε δ q := by simp [hddef, drawCount, hcardB]
        obtain ⟨⟨j0, hj0⟩⟩ := hB
        have hQ1 : (1 : ℝ) ≤ Q := by
          have : 1 ≤ natQmax q := by omega
          rw [hQdef]; exact_mod_cast this
        set L := rangeL C0 q with hLdef
        have hlogpos : 0 < Real.log (C0 + Q) := Real.log_pos (by linarith)
        have hL : 0 < L := lt_of_lt_of_le hlogpos (le_max_right _ _)
        have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
        have hm : 0 < (T : ℝ) * L ^ 2 * ℓ / (2 * ε ^ 2) := by positivity
        have hdge : (T : ℝ) * L ^ 2 * ℓ / (2 * ε ^ 2) ≤ d := by
          rw [hdeq, sampleSize]
          exact Nat.le_ceil _
        have hd : 0 < d := by
          have : (0 : ℝ) < d := lt_of_lt_of_le hm hdge
          exact_mod_cast this
        obtain ⟨hb1, hab, hb3⟩ := bracket_bounds hC0 hQ _ k hs
        obtain ⟨ha0, hlt⟩ := exec_pos_lt hC0 hQ hε _ k hs hr
        have hf : ∀ bb : Below q, 0 ≤ Real.log (c - q bb.1) ∧
            Real.log (c - q bb.1) ≤ 0 + L := by
          intro bb
          have h1 : (q bb.1 : ℝ) + 1 ≤ Q := by
            have := bb.2
            rw [hQdef]; exact_mod_cast this
          have hqb : (0 : ℝ) ≤ q bb.1 := by positivity
          have hQa := le_trans (le_max_left _ _) hb1
          have hc1 : 1 ≤ c - q bb.1 := by rw [hcdef]; linarith
          refine ⟨Real.log_nonneg hc1, ?_⟩
          rw [zero_add]
          refine le_trans (Real.log_le_log (by linarith) ?_) (le_max_right _ _)
          rw [hcdef]; linarith
        have hexp : Real.exp (-(2 * (d * (θ k * ε)) ^ 2 / (d * L ^ 2))) ≤
            Real.exp (-(ℓ * T * θ k ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have hdr : (0 : ℝ) < d := by exact_mod_cast hd
          have e1 : 2 * (d * (θ k * ε)) ^ 2 / (d * L ^ 2) =
              θ k ^ 2 * (2 * ε ^ 2 / L ^ 2 * d) := by
            field_simp
          rw [e1]
          have e2 : ℓ * T ≤ 2 * ε ^ 2 / L ^ 2 * d := by
            rw [div_le_iff₀ (by positivity)] at hdge
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            nlinarith
          have : ℓ * T * θ k ^ 2 ≤ θ k ^ 2 * (2 * ε ^ 2 / L ^ 2 * d) := by
            nlinarith [sq_nonneg (θ k)]
          linarith
        have hcardX : (Fintype.card (Fin d → Below q) : ℝ) =
            (Fintype.card (Below q) : ℝ) ^ d := by
          rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
        have : Nonempty (Below q) := ⟨⟨j0, hj0⟩⟩
        rcases lt_trichotomy C c with hc | hc | hc
        · calc (((univ : Finset (Fin d → Below q)).filter
                fun x => Bad k (Function.update ω kk x)).card : ℝ)
              ≤ (((univ : Finset (Fin d → Below q)).filter
                fun x => estimateU2 q d x c < U2 (realState q) c - θ k * ε).card : ℝ) := by
                gcongr 1
                refine Finset.card_le_card fun x hx => ?_
                simp only [mem_filter, mem_univ, true_and] at hx ⊢
                rcases hBad x hx with ⟨-, h⟩ | ⟨h, -⟩
                · exact h
                · exact absurd hc (not_lt.mpr h.le)
            _ ≤ (Fintype.card (Below q) : ℝ) ^ d *
                  Real.exp (-(2 * (d * (θ k * ε)) ^ 2 / (d * L ^ 2))) :=
                est_lower hN q c L hL hf d hd _ hθk0
            _ ≤ _ := by rw [hcardX, mul_comm]; gcongr
        · have : (univ : Finset (Fin d → Below q)).filter
              (fun x => Bad k (Function.update ω kk x)) = ∅ := by
            ext x
            simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hx
            rcases hBad x hx with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
          rw [this]; simpa using hpos
        · calc (((univ : Finset (Fin d → Below q)).filter
                fun x => Bad k (Function.update ω kk x)).card : ℝ)
              ≤ (((univ : Finset (Fin d → Below q)).filter
                fun x => U2 (realState q) c + θ k * ε < estimateU2 q d x c).card : ℝ) := by
                gcongr 1
                refine Finset.card_le_card fun x hx => ?_
                simp only [mem_filter, mem_univ, true_and] at hx ⊢
                rcases hBad x hx with ⟨h, -⟩ | ⟨-, h⟩
                · exact absurd hc (not_lt.mpr h.le)
                · exact h
            _ ≤ (Fintype.card (Below q) : ℝ) ^ d *
                  Real.exp (-(2 * (d * (θ k * ε)) ^ 2 / (d * L ^ 2))) :=
                est_upper hN q c L hL hf d hd _ hθk0
            _ ≤ _ := by rw [hcardX, mul_comm]; gcongr
      · -- no index below the maximum: no draws and no error
        have hE : IsEmpty (Below q) := not_nonempty_iff.mp hB
        have hd0 : d = 0 := by
          simp [hddef, drawCount, Fintype.card_eq_zero_iff.mpr hE]
        have hU20 : U2 (realState q) c = 0 := by
          rw [U2_eq hN q, Fintype.sum_empty, mul_zero]
        have : (univ : Finset (Fin d → Below q)).filter
            (fun x => Bad k (Function.update ω kk x)) = ∅ := by
          ext x
          simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hx
          have he : estimateU2 q d x c = 0 := by simp [estimateU2, hd0]
          rcases hBad x hx with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [he, hU20] at h <;> linarith
        rw [this]; simpa using hpos
  have hsum := Finset.sum_le_sum (s := univ) (fun ω _ => hper ω)
  rw [← hdc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have : (((univ : Finset (SampleArray C0 ε δ q)).filter (Bad k)).card : ℝ) *
      Fintype.card (Fin d → Below q) ≤
      (Real.exp (-(ℓ * T * θ k ^ 2)) * Fintype.card (SampleArray C0 ε δ q)) *
      Fintype.card (Fin d → Below q) := by linarith
  exact le_of_mul_le_mul_right this hX


open Classical in
/-- Step C: a union bound over the rounds. -/
theorem prob_of_bad {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (Bad : ℕ → Ω → Prop)
    (T : ℕ) (p : ℕ → ℝ) (δ : ℝ) (hA : ∀ ω, (∀ k < T, ¬ Bad k ω) → E ω)
    (hB : ∀ k < T, (((univ : Finset Ω).filter (Bad k)).card : ℝ) ≤ p k * Fintype.card Ω)
    (hsum : ∑ k ∈ range T, p k ≤ δ) :
    1 - δ ≤ (((univ : Finset Ω).filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hunion : (((univ : Finset Ω).filter (fun ω => ∃ k ∈ range T, Bad k ω)).card : ℝ) ≤
      ∑ k ∈ range T, (((univ : Finset Ω).filter (Bad k)).card : ℝ) := by
    have hsub : (univ : Finset Ω).filter (fun ω => ∃ k ∈ range T, Bad k ω)
        ⊆ (range T).biUnion (fun k => (univ : Finset Ω).filter (Bad k)) := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω
      obtain ⟨k, hk, hb⟩ := hω
      exact Finset.mem_biUnion.mpr ⟨k, hk, by simp [hb]⟩
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast this
  have hbad : (((univ : Finset Ω).filter (fun ω => ∃ k ∈ range T, Bad k ω)).card : ℝ) ≤
      δ * Fintype.card Ω := by
    refine hunion.trans ?_
    refine (Finset.sum_le_sum fun k hk => hB k (Finset.mem_range.mp hk)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum hΩ.le
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset Ω)) (fun ω => ∃ k ∈ range T, Bad k ω)
  have hsub : (univ : Finset Ω).filter (fun ω => ¬ ∃ k ∈ range T, Bad k ω) ⊆
      (univ : Finset Ω).filter E := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact hA ω (fun k hk hb => hω ⟨k, Finset.mem_range.mpr hk, hb⟩)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ] at hsplit
  have h2 : ((Fintype.card Ω : ℕ) : ℝ) =
      (((univ : Finset Ω).filter (fun ω => ∃ k ∈ range T, Bad k ω)).card : ℝ) +
      (((univ : Finset Ω).filter (fun ω => ¬ ∃ k ∈ range T, Bad k ω)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  have h3 : (((univ : Finset Ω).filter (fun ω => ¬ ∃ k ∈ range T, Bad k ω)).card : ℝ) ≤
      (((univ : Finset Ω).filter E).card : ℝ) := by exact_mod_cast h1
  rw [le_div_iff₀ hΩ]
  nlinarith

theorem hterm_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    Real.exp (-(Real.log (2 / δ) * roundsT ε * thetaSeq ε k ^ 2)) ≤
      (if k + 2 < roundsT ε then (δ / 2) ^ (roundsT ε - 2) else (δ / 2) ^ roundsT ε) := by
  set T := roundsT ε with hTdef
  have hℓ : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  by_cases hk : k + 2 < T
  · rw [if_pos hk]
    have hT3 : 3 ≤ T := by omega
    obtain ⟨-, -, a3, -⟩ := thetaT_props T hT3 hε (mul_two_pow_T_lt hε (by omega))
    rw [← exp_neg_mul_nat hδ]
    apply Real.exp_le_exp.mpr
    have hθk : thetaSeq ε k = thetaT T := by simp only [thetaSeq, ← hTdef, if_pos hk]
    rw [hθk]
    have hc : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc]
    nlinarith
  · rw [if_neg hk]
    have hθk : thetaSeq ε k = 1 := by simp only [thetaSeq, ← hTdef, if_neg hk]
    rw [hθk, ← exp_neg_mul_nat hδ]
    simp

theorem main (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ sampleProb C0 ε δ q (fun ω =>
      cost C0 (realState q) / (1 + 2 * ε) ≤ randomOutput C0 ε δ q ω ∧
      randomOutput C0 ε δ q ω ≤ cost C0 (realState q) * (1 + 2 * ε)) := by
  have hΩne := sampleArray_nonempty C0 ε δ q
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have : 0 ≤ sampleProb C0 ε δ q (fun ω =>
        cost C0 (realState q) / (1 + 2 * ε) ≤ randomOutput C0 ε δ q ω ∧
        randomOutput C0 ε δ q ω ≤ cost C0 (realState q) * (1 + 2 * ε)) := by
      unfold sampleProb; positivity
    linarith
  unfold sampleProb
  refine prob_of_bad _ (BadRound C0 ε δ q (natQmax q : ℝ) (cost C0 (realState q))
    (utility (realState q)) (thetaSeq ε)) (roundsT ε)
    (fun k => Real.exp (-(Real.log (2 / δ) * roundsT ε * thetaSeq ε k ^ 2))) δ
    (fun ω hω => stepA hN C0 hC0 q ε δ hε ω hω)
    (fun k hk => stepB hN C0 hC0 q ε δ hε hδ hδ1 (thetaSeq ε)
      (fun k => (thetaSeq_facts hε k).1) k hk) ?_
  refine le_trans (Finset.sum_le_sum fun k _ => hterm_le hε hδ hδ1 k) ?_
  have := fail_sum_le (roundsT ε) (u := δ / 2) (by positivity) (by linarith)
  linarith


/-- The two-sided bad event of Lemma 3.3: round `k` is executed and `|Û₂ − U₂(Ĉ)| > ε`. -/
def BadRound3 (C0 ε δ : ℝ) (q : Fin N → ℕ) (Q : ℝ) (k : ℕ) (ω : SampleArray C0 ε δ q) : Prop :=
  ∃ a b, alg2State C0 ε Q (sampledEstimate C0 ε δ q ω) k = .active a b ∧
    Real.exp ε < b / a ∧
    ε < |sampledU2 C0 ε δ q ω k ((a + b) / 2) - U2 (realState q) ((a + b) / 2)|

/-- Containment `C ∈ [a, b]` along the run, from accuracy `ε` in the misleading direction. -/
theorem contain_of_good {C0 ε Q C : ℝ} (U : ℝ → ℝ) (u : ℕ → ℝ → ℝ)
    (hC0 : 0 < C0) (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hC : max Q C0 ≤ C ∧ C ≤ C0 + Q)
    (hS1 : ∀ c, Q < c → Real.log C0 < U c → C ≤ c)
    (hS2 : ∀ c, Q < c → U c ≤ Real.log C0 → c ≤ C)
    (hgood : ∀ k a b, alg2State C0 ε Q u k = .active a b → Real.exp ε < b / a →
      (C < (a + b) / 2 → U ((a + b) / 2) - ε ≤ u k ((a + b) / 2)) ∧
      ((a + b) / 2 < C → u k ((a + b) / 2) ≤ U ((a + b) / 2) + ε)) :
    ∀ k a b, alg2State C0 ε Q u k = .active a b → a ≤ C ∧ C ≤ b := by
  intro k
  induction k with
  | zero =>
    intro a b h
    simp only [alg2State, Alg2State.active.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hC
  | succ k ih =>
    intro a b h
    simp only [alg2State] at h
    cases hs : alg2State C0 ε Q u k with
    | broke c => rw [hs, alg2Step] at h; cases h
    | active l r =>
      obtain ⟨hlC, hCr⟩ := ih l r hs
      rw [hs, alg2Step] at h
      split_ifs at h with e1 e2 e3 <;>
        simp only [Alg2State.active.injEq, reduceCtorEq] at h
      · obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl0, hlr⟩ := exec_pos_lt hC0 hQ hε u k hs e1
        have hQl := le_trans (le_max_left _ _) (bracket_bounds hC0 hQ u k hs).1
        refine ⟨hlC, ?_⟩
        by_contra hc; push Not at hc
        have := (hgood k l r hs e1).2 hc
        exact absurd (hS1 ((l + r) / 2) (by linarith) (by linarith)) (by linarith)
      · obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl0, hlr⟩ := exec_pos_lt hC0 hQ hε u k hs e1
        have hQl := le_trans (le_max_left _ _) (bracket_bounds hC0 hQ u k hs).1
        refine ⟨?_, hCr⟩
        by_contra hc; push Not at hc
        have := (hgood k l r hs e1).1 hc
        exact absurd (hS2 ((l + r) / 2) (by linarith) (by linarith)) (by linarith)
      · obtain ⟨rfl, rfl⟩ := h; exact ⟨hlC, hCr⟩

theorem nat_mul_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (T : ℕ) :
    (T : ℝ) * u ^ T ≤ u := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [hu0]
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  have hn : (n : ℝ) + 1 ≤ 2 ^ n := by
    have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast this
  have hun : u ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ hu0 hu n
  have h2 : ((n : ℝ) + 1) * (1 / 2) ^ n ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact hn
  push_cast
  calc ((n : ℝ) + 1) * u ^ (n + 1) = u * (((n : ℝ) + 1) * u ^ n) := by ring
    _ ≤ u * (((n : ℝ) + 1) * (1 / 2) ^ n) := by gcongr
    _ ≤ u * 1 := by gcongr
    _ = u := mul_one u

open Classical in
/-- Two-sided per-round bound for Lemma 3.3. -/
theorem stepB3 (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℕ) (ε δ : ℝ) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (k : ℕ)
    (hk : k < roundsT ε) :
    (((univ : Finset (SampleArray C0 ε δ q)).filter
        (BadRound3 C0 ε δ q (natQmax q : ℝ) k)).card : ℝ) ≤
      2 * Real.exp (-(Real.log (2 / δ) * roundsT ε * 1 ^ 2)) *
        Fintype.card (SampleArray C0 ε δ q) := by
  have hΩne := sampleArray_nonempty C0 ε δ q
  set T := roundsT ε with hTdef
  set Q : ℝ := (natQmax q : ℝ) with hQdef
  set C := cost C0 (realState q) with hCdef
  set U := utility (realState q) with hUdef
  set ℓ := Real.log (2 / δ) with hℓdef
  set Bad := BadRound3 C0 ε δ q Q with hBaddef
  set θ : ℕ → ℝ := fun _ => 1 with hθdef
  have hℓ : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hQ : 0 ≤ Q := by positivity
  have hθfacts : ∀ k, 0 ≤ θ k := fun _ => zero_le_one
  set kk : Fin T := ⟨k, hk⟩ with hkk
  set d := drawCount C0 ε δ q with hddef
  have hXne : Nonempty (Fin d → Below q) := ⟨(Classical.choice hΩne) kk⟩
  have hX : (0 : ℝ) < Fintype.card (Fin d → Below q) := by exact_mod_cast Fintype.card_pos
  have hdc := card_filter_mul_card (Bad k) kk
  have hpos : 0 ≤ 2 * Real.exp (-(ℓ * T * θ k ^ 2)) * Fintype.card (Fin d → Below q) := by
    positivity
  have hper : ∀ ω : SampleArray C0 ε δ q,
      (((univ : Finset (Fin d → Below q)).filter
          fun x => Bad k (Function.update ω kk x)).card : ℝ) ≤
        2 * Real.exp (-(ℓ * T * θ k ^ 2)) * Fintype.card (Fin d → Below q) := by
    intro ω
    have hstate : ∀ x : Fin d → Below q,
        alg2State C0 ε Q (sampledEstimate C0 ε δ q (Function.update ω kk x)) k
          = alg2State C0 ε Q (sampledEstimate C0 ε δ q ω) k := by
      intro x
      apply alg2State_congr
      intro j hj
      funext c
      simp only [sampledEstimate, sampledU2]
      split_ifs with h
      · rw [Function.update_of_ne]
        intro heq; have := congrArg Fin.val heq; simp [kk] at this; omega
      · rfl
    have hsamp : ∀ (x : Fin d → Below q) c,
        sampledU2 C0 ε δ q (Function.update ω kk x) k c = estimateU2 q d x c := by
      intro x c
      simp only [sampledU2]
      rw [dif_pos (show k < roundsT ε from hk), hkk, Function.update_self]
    have hUdec : ∀ c, U c = U1 (realState q) c + U2 (realState q) c :=
      fun c => utility_eq_U1_add_U2 hN q c
    cases hs : alg2State C0 ε Q (sampledEstimate C0 ε δ q ω) k with
    | broke c =>
      have : (univ : Finset (Fin d → Below q)).filter
          (fun x => Bad k (Function.update ω kk x)) = ∅ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨a, b, h, -⟩; rw [hstate, hs] at h; cases h
      rw [this]; simpa using hpos
    | active a b =>
      by_cases hr : Real.exp ε < b / a
      swap
      · have : (univ : Finset (Fin d → Below q)).filter
            (fun x => Bad k (Function.update ω kk x)) = ∅ := by
          ext x
          simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨a', b', h, hr', -⟩
          rw [hstate, hs] at h
          simp only [Alg2State.active.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hr hr'
        rw [this]; simpa using hpos
      set c := (a + b) / 2 with hcdef
      have hBad : ∀ x : Fin d → Below q, Bad k (Function.update ω kk x) →
          (estimateU2 q d x c < U2 (realState q) c - θ k * ε ∨
           U2 (realState q) c + θ k * ε < estimateU2 q d x c) := by
        intro x hx
        obtain ⟨a', b', h, -, hor⟩ := hx
        rw [hstate, hs] at h
        simp only [Alg2State.active.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hsamp] at hor
        simp only [hθdef, one_mul]
        rcases lt_abs.mp hor with h1 | h1
        · right; linarith
        · left; linarith
      have hθk0 : 0 ≤ θ k * ε := mul_nonneg (hθfacts k) hε.le
      by_cases hB : Nonempty (Below q)
      · have hcardB : Fintype.card (Below q) ≠ 0 := Fintype.card_ne_zero
        have hdeq : d = sampleSize C0 ε δ q := by simp [hddef, drawCount, hcardB]
        obtain ⟨⟨j0, hj0⟩⟩ := hB
        have hQ1 : (1 : ℝ) ≤ Q := by
          have : 1 ≤ natQmax q := by omega
          rw [hQdef]; exact_mod_cast this
        set L := rangeL C0 q with hLdef
        have hlogpos : 0 < Real.log (C0 + Q) := Real.log_pos (by linarith)
        have hL : 0 < L := lt_of_lt_of_le hlogpos (le_max_right _ _)
        have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
        have hm : 0 < (T : ℝ) * L ^ 2 * ℓ / (2 * ε ^ 2) := by positivity
        have hdge : (T : ℝ) * L ^ 2 * ℓ / (2 * ε ^ 2) ≤ d := by
          rw [hdeq, sampleSize]
          exact Nat.le_ceil _
        have hd : 0 < d := by
          have : (0 : ℝ) < d := lt_of_lt_of_le hm hdge
          exact_mod_cast this
        obtain ⟨hb1, hab, hb3⟩ := bracket_bounds hC0 hQ _ k hs
        obtain ⟨ha0, hlt⟩ := exec_pos_lt hC0 hQ hε _ k hs hr
        have hf : ∀ bb : Below q, 0 ≤ Real.log (c - q bb.1) ∧
            Real.log (c - q bb.1) ≤ 0 + L := by
          intro bb
          have h1 : (q bb.1 : ℝ) + 1 ≤ Q := by
            have := bb.2
            rw [hQdef]; exact_mod_cast this
          have hqb : (0 : ℝ) ≤ q bb.1 := by positivity
          have hQa := le_trans (le_max_left _ _) hb1
          have hc1 : 1 ≤ c - q bb.1 := by rw [hcdef]; linarith
          refine ⟨Real.log_nonneg hc1, ?_⟩
          rw [zero_add]
          refine le_trans (Real.log_le_log (by linarith) ?_) (le_max_right _ _)
          rw [hcdef]; linarith
        have hexp : Real.exp (-(2 * (d * (θ k * ε)) ^ 2 / (d * L ^ 2))) ≤
            Real.exp (-(ℓ * T * θ k ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have hdr : (0 : ℝ) < d := by exact_mod_cast hd
          have e1 : 2 * (d * (θ k * ε)) ^ 2 / (d * L ^ 2) =
              θ k ^ 2 * (2 * ε ^ 2 / L ^ 2 * d) := by
            field_simp
          rw [e1]
          have e2 : ℓ * T ≤ 2 * ε ^ 2 / L ^ 2 * d := by
            rw [div_le_iff₀ (by positivity)] at hdge
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            nlinarith
          have : ℓ * T * θ k ^ 2 ≤ θ k ^ 2 * (2 * ε ^ 2 / L ^ 2 * d) := by
            nlinarith [sq_nonneg (θ k)]
          linarith
        have hcardX : (Fintype.card (Fin d → Below q) : ℝ) =
            (Fintype.card (Below q) : ℝ) ^ d := by
          rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
        have : Nonempty (Below q) := ⟨⟨j0, hj0⟩⟩
        have hlow := est_lower hN q c L hL hf d hd _ hθk0
        have hupp := est_upper hN q c L hL hf d hd _ hθk0
        calc (((univ : Finset (Fin d → Below q)).filter
              fun x => Bad k (Function.update ω kk x)).card : ℝ)
            ≤ (((univ : Finset (Fin d → Below q)).filter
                fun x => estimateU2 q d x c < U2 (realState q) c - θ k * ε).card : ℝ) +
              (((univ : Finset (Fin d → Below q)).filter
                fun x => U2 (realState q) c + θ k * ε < estimateU2 q d x c).card : ℝ) := by
              have hsub : (univ : Finset (Fin d → Below q)).filter
                  (fun x => Bad k (Function.update ω kk x)) ⊆
                  (univ : Finset (Fin d → Below q)).filter
                    (fun x => estimateU2 q d x c < U2 (realState q) c - θ k * ε) ∪
                  (univ : Finset (Fin d → Below q)).filter
                    (fun x => U2 (realState q) c + θ k * ε < estimateU2 q d x c) := by
                intro x hx
                simp only [mem_filter, mem_univ, true_and, mem_union] at hx ⊢
                exact hBad x hx
              have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              exact_mod_cast this
          _ ≤ 2 * ((Fintype.card (Below q) : ℝ) ^ d *
                Real.exp (-(2 * (d * (θ k * ε)) ^ 2 / (d * L ^ 2)))) := by linarith
          _ ≤ _ := by
              rw [hcardX]
              have := mul_le_mul_of_nonneg_left hexp
                (show (0 : ℝ) ≤ (Fintype.card (Below q) : ℝ) ^ d by positivity)
              nlinarith
      · -- no index below the maximum: no draws and no error
        have hE : IsEmpty (Below q) := not_nonempty_iff.mp hB
        have hd0 : d = 0 := by
          simp [hddef, drawCount, Fintype.card_eq_zero_iff.mpr hE]
        have hU20 : U2 (realState q) c = 0 := by
          rw [U2_eq hN q, Fintype.sum_empty, mul_zero]
        have : (univ : Finset (Fin d → Below q)).filter
            (fun x => Bad k (Function.update ω kk x)) = ∅ := by
          ext x
          simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hx
          have he : estimateU2 q d x c = 0 := by simp [estimateU2, hd0]
          rcases hBad x hx with h | h <;> rw [he, hU20] at h <;> linarith
        rw [this]; simpa using hpos
  have hsum := Finset.sum_le_sum (s := univ) (fun ω _ => hper ω)
  rw [← hdc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have : (((univ : Finset (SampleArray C0 ε δ q)).filter (Bad k)).card : ℝ) *
      Fintype.card (Fin d → Below q) ≤
      (2 * Real.exp (-(ℓ * T * θ k ^ 2)) * Fintype.card (SampleArray C0 ε δ q)) *
      Fintype.card (Fin d → Below q) := by linarith
  exact le_of_mul_le_mul_right this hX


/-- **Lemma 3.3.** -/
theorem lemma33 (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ sampleProb C0 ε δ q (fun ω =>
      (∀ k : ℕ, ∀ a b : ℝ,
          alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
          Real.exp ε < b / a →
          |sampledU2 C0 ε δ q ω k ((a + b) / 2) - U2 (realState q) ((a + b) / 2)| ≤ ε) ∧
      (∀ k : ℕ, ∀ a b : ℝ,
          alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
          a ≤ cost C0 (realState q) ∧ cost C0 (realState q) ≤ b)) := by
  have hΩne := sampleArray_nonempty C0 ε δ q
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · have : 0 ≤ sampleProb C0 ε δ q (fun ω =>
      (∀ k : ℕ, ∀ a b : ℝ,
          alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
          Real.exp ε < b / a →
          |sampledU2 C0 ε δ q ω k ((a + b) / 2) - U2 (realState q) ((a + b) / 2)| ≤ ε) ∧
      (∀ k : ℕ, ∀ a b : ℝ,
          alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
          a ≤ cost C0 (realState q) ∧ cost C0 (realState q) ≤ b)) := by
      unfold sampleProb; positivity
    linarith
  have hQ : (0 : ℝ) ≤ (natQmax q : ℝ) := by positivity
  have hqmax : qmax (realState q) = (natQmax q : ℝ) := qmax_realState hN q
  have hq0 : ∀ j, 0 ≤ realState q j := fun j => by simp [realState]
  have hC := prop31 N hN C0 hC0 (realState q) hq0
  rw [hqmax] at hC
  unfold sampleProb
  refine prob_of_bad _ (BadRound3 C0 ε δ q (natQmax q : ℝ)) (roundsT ε)
    (fun _ => 2 * Real.exp (-(Real.log (2 / δ) * roundsT ε * 1 ^ 2))) δ ?_
    (fun k hk => stepB3 hN C0 hC0 q ε δ hε hδ hδ1 k hk) ?_
  · intro ω hω
    have herr : ∀ k : ℕ, ∀ a b : ℝ,
        alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
        Real.exp ε < b / a →
        |sampledU2 C0 ε δ q ω k ((a + b) / 2) - U2 (realState q) ((a + b) / 2)| ≤ ε := by
      intro k a b hs hr
      have hkT := exec_lt_T hC0 hQ hε _ k a b hs hr
      by_contra hcon; push Not at hcon
      exact hω k hkT ⟨a, b, hs, hr, hcon⟩
    refine ⟨herr, ?_⟩
    refine contain_of_good (utility (realState q)) (sampledEstimate C0 ε δ q ω) hC0 hQ hε
      ⟨by rw [max_comm]; exact hC.1, by linarith [hC.2]⟩ ?_ ?_ ?_
    · intro c hc hU
      exact cost_le_of_mem (realState q) (by rw [hqmax]; exact hc) hU.le
    · intro c hc hU
      exact le_cost hN hC0 (realState q) hq0 (by rw [hqmax]; exact hc) hU
    · intro k a b hs hr
      have he := abs_le.mp (herr k a b hs hr)
      have hdec := utility_eq_U1_add_U2 hN q ((a + b) / 2)
      simp only [sampledEstimate]
      constructor <;> intro _ <;> linarith [he.1, he.2]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_pow, mul_one,
      exp_neg_mul_nat hδ]
    have := nat_mul_pow_le (u := δ / 2) (by positivity) (by linarith) (roundsT ε)
    linarith

end LogUtilityMarketMaker.Aux

open LogUtilityMarketMaker in
theorem solution (N : ℕ) (hN : 1 ≤ N) (C0 : ℝ) (hC0 : 0 < C0) (q : Fin N → ℕ) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ sampleProb C0 ε δ q (fun ω =>
      (∀ k : ℕ, ∀ a b : ℝ,
          alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
          Real.exp ε < b / a →
          |sampledU2 C0 ε δ q ω k ((a + b) / 2) - U2 (realState q) ((a + b) / 2)| ≤ ε) ∧
      (∀ k : ℕ, ∀ a b : ℝ,
          alg2State C0 ε (natQmax q : ℝ) (sampledEstimate C0 ε δ q ω) k = .active a b →
          a ≤ cost C0 (realState q) ∧ cost C0 (realState q) ≤ b)) :=
  LogUtilityMarketMaker.Aux.lemma33 hN C0 hC0 q ε δ hε hδ
