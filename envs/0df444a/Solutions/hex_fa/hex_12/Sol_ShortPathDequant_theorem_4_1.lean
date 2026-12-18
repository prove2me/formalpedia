-- Prove2me | solution 1 for ShortPathDequant.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:00:50.464096+00:00
-- url     : https://prove2.me/submissions/ec92d869-90d5-44f1-aa05-a2299dca4118

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog
import Theorems.hex_84.hex_43.Thm_ShortPathDequant_theorem_2_4
import Theorems.hex_c3.hex_93.Thm_ShortPathDequant_theorem_3_3

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology

/-- The point mass of the product distribution is a product over the coordinates. -/
private lemma flipWeight_eq_prod {n : ℕ} (q : ℝ) (t : Cube n) :
    flipWeight q t = ∏ i, (if t i = true then q else 1 - q) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  unfold flipWeight wt
  congr 2
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => t i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Sums of coordinatewise products over the cube factorise. -/
private lemma sum_prod_eq {n : ℕ} (g : Fin n → Bool → ℝ) :
    ∑ t : Cube n, ∏ i, g i (t i) = ∏ i, ∑ b : Bool, g i b :=
  (Fintype.prod_sum g).symm

/-- The probability of an event depending on the single coordinate `i`. -/
private lemma flipProb_coord {n : ℕ} (q : ℝ) (i : Fin n) (E : Bool → Prop) [DecidablePred E] :
    flipProb q (univ.filter fun t : Cube n => E (t i))
      = ∑ b : Bool, (if E b then (1 : ℝ) else 0) * (if b = true then q else 1 - q) := by
  unfold flipProb
  rw [Finset.sum_filter]
  have h : ∀ t : Cube n, (if E (t i) then flipWeight q t else 0)
      = ∏ j, ((if j = i then (if E (t j) then (1 : ℝ) else 0) else 1) *
          (if t j = true then q else 1 - q)) := by
    intro t
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i, if_pos (mem_univ i),
      ← flipWeight_eq_prod]
    split_ifs <;> simp
  simp_rw [h]
  rw [sum_prod_eq (fun j b => (if j = i then (if E b then (1 : ℝ) else 0) else 1) *
    (if b = true then q else 1 - q))]
  have h2 : ∀ j : Fin n, ∑ b : Bool, (if j = i then (if E b then (1 : ℝ) else 0) else 1) *
      (if b = true then q else 1 - q)
      = if j = i then ∑ b : Bool, (if E b then (1 : ℝ) else 0) * (if b = true then q else 1 - q)
        else 1 := by
    intro j
    split_ifs with hj
    · rfl
    · simp [Fintype.sum_bool]
  simp_rw [h2]
  rw [Finset.prod_ite_eq' univ i, if_pos (mem_univ i)]

/-- `sgn (a xor b) = sgn a * sgn b`. -/
private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-- The noisy expectation of one monomial. -/
private lemma sum_monomial {n : ℕ} (q : ℝ) (x : Cube n) (S : Finset (Fin n)) :
    ∑ t : Cube n, flipWeight q t * ∏ i ∈ S, sgn (odot x t i)
      = (1 - 2 * q) ^ S.card * ∏ i ∈ S, sgn (x i) := by
  have h : ∀ t : Cube n, flipWeight q t * ∏ i ∈ S, sgn (odot x t i)
      = ∏ j, ((if t j = true then q else 1 - q) *
          (if j ∈ S then sgn (xor (x j) (t j)) else 1)) := by
    intro t
    rw [Finset.prod_mul_distrib, ← flipWeight_eq_prod, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  simp_rw [h]
  rw [sum_prod_eq (fun j b => (if b = true then q else 1 - q) *
    (if j ∈ S then sgn (xor (x j) b) else 1))]
  have h2 : ∀ j : Fin n, ∑ b : Bool, (if b = true then q else 1 - q) *
      (if j ∈ S then sgn (xor (x j) b) else 1)
      = if j ∈ S then (1 - 2 * q) * sgn (x j) else 1 := by
    intro j
    split_ifs with hj
    · rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false, sgn_xor]
      simp only [sgn, if_true, Bool.false_eq_true, if_false]
      ring
    · simp [Fintype.sum_bool]
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const]

/-- The noisy expectation of a homogeneous objective. -/
private lemma expect_eval {n k : ℕ} (P : HomogPoly n k) (x : Cube n) (q : ℝ) :
    ∑ t : Cube n, flipWeight q t * P.eval (odot x t) = (1 - 2 * q) ^ k * P.eval x := by
  unfold HomogPoly.eval
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ S ∈ P.F, ∑ t : Cube n, flipWeight q t * (P.c S * ∏ i ∈ S, sgn (odot x t i))
      = (1 - 2 * q) ^ k * (P.c S * ∏ i ∈ S, sgn (x i)) := by
    intro S hS
    have h1 : ∀ t : Cube n, flipWeight q t * (P.c S * ∏ i ∈ S, sgn (odot x t i))
        = P.c S * (flipWeight q t * ∏ i ∈ S, sgn (odot x t i)) := fun t => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, sum_monomial, P.card_eq S hS]
    ring
  rw [Finset.sum_congr rfl h]

/-- The point masses are nonnegative. -/
private lemma flipWeight_nonneg {n : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : Cube n) :
    0 ≤ flipWeight q t := by
  unfold flipWeight
  exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)

/-- The point masses sum to one. -/
private lemma flipWeight_sum {n : ℕ} (q : ℝ) : ∑ t : Cube n, flipWeight q t = 1 := by
  simp_rw [flipWeight_eq_prod]
  rw [sum_prod_eq (fun _ b => if b = true then q else 1 - q)]
  simp [Fintype.sum_bool]

/-- A homogeneous objective of degree `k ≥ 1` has `H_min ≤ 0`. -/
private lemma Hmin_nonpos_homog {n k : ℕ} (hk : 1 ≤ k) (P : HomogPoly n k) : Hmin P.eval ≤ 0 := by
  obtain ⟨xstar, -, hxmin⟩ := Finset.univ.exists_min_image P.eval Finset.univ_nonempty
  have h := expect_eval P xstar (1 / 2)
  have hk0 : (1 - 2 * (1 / 2 : ℝ)) ^ k = 0 := by
    rw [show (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num]
    exact zero_pow (by omega)
  rw [hk0, zero_mul] at h
  have hHge : ∀ x, Hmin P.eval ≤ P.eval x := fun x => Finset.inf'_le _ (Finset.mem_univ x)
  have hlow : ∑ t : Cube n, flipWeight (1 / 2) t * Hmin P.eval
      ≤ ∑ t : Cube n, flipWeight (1 / 2) t * P.eval (odot xstar t) :=
    Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (hHge _) (flipWeight_nonneg _ (by norm_num) (by norm_num) t)
  rw [← Finset.sum_mul, flipWeight_sum, one_mul, h] at hlow
  exact hlow

/-- **Theorem 4.1** (Main theorem for MAX-Ek-LIN2), arXiv:2604.12131v1, p. 19 (PDF 21).

`H_min` is given. Fix `k ≥ 1`, `η ∈ (0, 1)` and `γ > 0`. There is `f = o(n)` (depending only on
`k, η, γ`) such that for every `n` and every homogeneous degree-`k` objective `H` on `{−1, 1}^n`
(the centered MAX-Ek-LIN2 objective) with `|T_η| ≤ 2^{(1−γ)n}`, and every `δ ∈ (0, 1)`, the
algorithm `linOutput`/`linSteps` (rejection-sample a uniform point of `T_η` using `H_min`,
enumerate `B(x, r^ns_η)`, stop at a point of value `H_min`) outputs an optimum assignment within
`2^{(1−c)n + f(n)}/δ` steps with probability at least `1 − δ`, where `c = min{γ, h(q_η)}`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) (η γ : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hγ : 0 < γ) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (P : HomogPoly n k),
        ((thresholdSet P.eval η).card : ℝ) ≤ 2 ^ ((1 - γ) * n) →
        ∀ δ : ℝ, 0 < δ → δ < 1 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
          (Z : ℕ → Ω → Cube n), IsUniformSource Pr Z →
          1 - δ ≤ Pr.real {ω |
            (∃ y, linOutput P η (fun j => Z j ω) = some y ∧ P.eval y = Hmin P.eval) ∧
            linSteps P η (fun j => Z j ω)
              ≤ ENNReal.ofReal (2 ^ ((1 - min γ (h (qEta k η))) * n + f n) / δ)} := by
  classical
  obtain ⟨g, hg, n₀, h33⟩ := theorem_3_3 k hk η hη0 hη1
  set q := qEta k η with hqdef
  have hhq1 : h q ≤ 1 := by
    unfold h
    rw [div_le_one (Real.log_pos one_lt_two)]
    exact Real.binEntropy_le_log_two
  set ind : ℕ → ℝ := fun n => if n < n₀ then (n : ℝ) else 0 with hind
  have hind_lo : IsLittleON ind := by
    unfold IsLittleON
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    simp [hind, not_lt.mpr hn]
  have habs : ∀ g' : ℕ → ℝ, IsLittleON g' → IsLittleON (fun n => |g' n|) := by
    intro g' hg'
    unfold IsLittleON at hg' ⊢
    have h := hg'.abs
    simp only [abs_zero] at h
    refine h.congr fun n => ?_
    rw [abs_div, Nat.abs_cast]
  have hsum : ∀ a b : ℕ → ℝ, IsLittleON a → IsLittleON b → IsLittleON (fun n => a n + b n) := by
    intro a b ha hb
    unfold IsLittleON at ha hb ⊢
    have h := ha.add hb
    simp only [add_zero] at h
    refine h.congr fun n => ?_
    rw [add_div]
  set g1 : ℕ → ℝ := fun n => |g n| with hg1
  set g2 : ℕ → ℝ := fun n => |g n| + ind n with hg2
  obtain ⟨f0, hf0, h24⟩ := theorem_2_4 g1 g2 (habs g hg) (hsum _ _ (habs g hg) hind_lo)
    (fun _ => 1) ⟨1, 0, fun n => by simp⟩
  refine ⟨fun n => f0 n + ind n, hsum _ _ hf0 hind_lo, ?_⟩
  intro n P hT δ hδ0 hδ1 Ω _ Pr _ Z hZ
  obtain ⟨hZm, hZind, hZlaw⟩ := hZ
  have hall : ∀ s : Set (Cube n), MeasurableSet s := fun s => s.toFinite.measurableSet
  obtain ⟨xstar, -, hxmin⟩ := Finset.univ.exists_min_image P.eval Finset.univ_nonempty
  have hxstar : P.eval xstar = Hmin P.eval := by
    apply le_antisymm
    · obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty P.eval
      rw [Hmin, hy]
      exact hxmin y (Finset.mem_univ y)
    · exact Finset.inf'_le _ (Finset.mem_univ xstar)
  have hH0 := Hmin_nonpos_homog hk P
  have hcube : (Fintype.card (Cube n) : ℝ) = 2 ^ ((1 : ℝ) * n) := by
    rw [one_mul, Real.rpow_natCast]
    simp [Cube]
  have hball_le : ∀ x : Cube n, ((ball x (rNs k n η)).card : ℝ) ≤ 2 ^ ((1 : ℝ) * n) := by
    intro x
    rw [← hcube]
    exact_mod_cast Finset.card_le_univ _
  set B : ℝ := 2 ^ ((1 - min γ (h q)) * n + (f0 n + ind n)) with hB
  have hBpos : 0 < B := Real.rpow_pos_of_pos two_pos _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsteps : ∀ ω, linSteps P η (fun j => Z j ω)
      = rsSteps (thresholdSet P.eval η) (fun x => ball x (rNs k n η))
          (fun y => decide (P.eval y = Hmin P.eval)) (((fun _ : ℕ => (1 : NNReal)) n : NNReal) : ℝ≥0∞)
          (fun x => ((ball x (rNs k n η)).card : ℝ≥0∞)) (fun j => Z j ω) := by
    intro ω
    simp [linSteps]
  -- the expected running time
  have hE : ∫⁻ ω, linSteps P η (fun j => Z j ω) ∂Pr ≤ ENNReal.ofReal B := by
    simp_rw [hsteps]
    have hcost : ∀ (κ : ℝ), (∀ x : Cube n, ((ball x (rNs k n η)).card : ℝ) ≤ 2 ^ (κ * n + g2 n)) →
        ∀ x ∈ thresholdSet P.eval η, ((ball x (rNs k n η)).card : ℝ≥0∞)
          ≤ ENNReal.ofReal (2 ^ (κ * n + g2 n)) := by
      intro κ hκ x _
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hκ x)
    by_cases hsmall : n < n₀
    · -- small `n`: the trivial successful set `{x*}`
      have hindn : ind n = n := by simp [hind, hsmall]
      have key := h24 n P.eval η γ 0 hη0 hη1 {xstar} (fun x => ball x (rNs k n η))
        (fun x => ((ball x (rNs k n η)).card : ℝ≥0∞))
        (by
          intro x hx
          rw [Finset.mem_singleton] at hx
          subst hx
          simp only [thresholdSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hxstar]
          nlinarith)
        (by
          intro x hx
          rw [Finset.mem_singleton] at hx
          subst hx
          exact ⟨x, by simp [ball], hxstar⟩)
        hT
        (by
          rw [Finset.card_singleton, Nat.cast_one]
          apply Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          simp only [zero_mul, zero_sub, hg1, neg_nonpos]
          exact abs_nonneg _)
        (hcost 0 (fun x => (hball_le x).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by simp only [zero_mul, zero_add, hg2, hindn, one_mul]; linarith [abs_nonneg (g n)]))))
        Pr Z ⟨hZm, hZind, hZlaw⟩
      refine key.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_))
      rw [hindn, min_eq_right hγ.le]
      have : min γ (h q) ≤ 1 := (min_le_right _ _).trans hhq1
      nlinarith
    · have hn₀ : n₀ ≤ n := not_lt.mp hsmall
      have hindn : ind n = 0 := by simp [hind, hsmall]
      by_cases hP : ∃ x, P.eval x ≠ 0
      · obtain ⟨hS1, hS2, hS3, hS4⟩ := h33 n hn₀ P hP xstar hxstar
        have key := h24 n P.eval η γ (h q) hη0 hη1 (nsSuccessfulSet k P.eval η xstar)
          (fun x => ball x (rNs k n η)) (fun x => ((ball x (rNs k n η)).card : ℝ≥0∞))
          hS1 (fun x hx => (hS2 x hx).2) hT
          (hS3.trans' (Real.rpow_le_rpow_of_exponent_le one_le_two
            (by simp only [hg1]; linarith [le_abs_self (g n)])))
          (hcost (h q) (fun x => (hS4 x).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
            (by simp only [hg2, hindn, add_zero]; linarith [le_abs_self (g n)]))))
          Pr Z ⟨hZm, hZind, hZlaw⟩
        refine key.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
          one_le_two ?_))
        rw [hindn]
        linarith
      · -- the zero objective: every point is optimal
        push_neg at hP
        have hHmin : Hmin P.eval = 0 := by rw [← hxstar, hP]
        have key := h24 n P.eval η γ 1 hη0 hη1 Finset.univ
          (fun x => ball x (rNs k n η)) (fun x => ((ball x (rNs k n η)).card : ℝ≥0∞))
          (by
            intro x _
            simp only [thresholdSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hP x, hHmin]
            simp)
          (fun x _ => ⟨x, by simp [ball], by rw [hP x, hHmin]⟩) hT
          (by
            rw [Finset.card_univ, hcube]
            apply Real.rpow_le_rpow_of_exponent_le one_le_two
            simp only [hg1]
            linarith [abs_nonneg (g n)])
          (hcost 1 (fun x => (hball_le x).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
            (by simp only [hg2, hindn, add_zero]; linarith [abs_nonneg (g n)]))))
          Pr Z ⟨hZm, hZind, hZlaw⟩
        refine key.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
          one_le_two ?_))
        rw [hindn]
        have : min γ (h q) ≤ min γ 1 := min_le_min_left _ hhq1
        nlinarith
  -- measurability of the running time
  have hmeas : Measurable fun ω => linSteps P η (fun j => Z j ω) := by
    unfold linSteps rsSteps
    refine Measurable.ennreal_tsum fun j => ?_
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {ω | ∀ i < j, ¬ rsAccepts (thresholdSet P.eval η) (fun x => ball x (rNs k n η))
          (fun y => decide (P.eval y = Hmin P.eval)) (Z i ω)} =
          ⋂ i ∈ Finset.range j, Z i ⁻¹' {x | ¬ rsAccepts (thresholdSet P.eval η)
            (fun x => ball x (rNs k n η)) (fun y => decide (P.eval y = Hmin P.eval)) x} := by
        ext ω
        simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun i _ => (hZm i) (hall _)
    · apply Measurable.const_add
      apply Measurable.ite
      · exact (hZm j) (hall _)
      · exact (measurable_of_countable (fun x : Cube n =>
          ((ball x (rNs k n η)).card : ℝ≥0∞))).comp (hZm j)
      · exact measurable_const
  -- Markov's inequality
  have hε0 : ENNReal.ofReal (B / δ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact div_pos hBpos hδ0
  have hmarkov := meas_ge_le_lintegral_div (μ := Pr) hmeas.aemeasurable hε0 ENNReal.ofReal_ne_top
  have hratio : (∫⁻ ω, linSteps P η (fun j => Z j ω) ∂Pr) / ENNReal.ofReal (B / δ)
      ≤ ENNReal.ofReal δ := by
    calc (∫⁻ ω, linSteps P η (fun j => Z j ω) ∂Pr) / ENNReal.ofReal (B / δ)
        ≤ ENNReal.ofReal B / ENNReal.ofReal (B / δ) := by gcongr
      _ = ENNReal.ofReal (B / (B / δ)) := (ENNReal.ofReal_div_of_pos (div_pos hBpos hδ0)).symm
      _ = ENNReal.ofReal δ := by
          congr 1
          field_simp
  have hbad : Pr.real {ω | ENNReal.ofReal (B / δ) ≤ linSteps P η (fun j => Z j ω)} ≤ δ := by
    rw [measureReal_def]
    have := hmarkov.trans hratio
    calc (Pr {ω | ENNReal.ofReal (B / δ) ≤ linSteps P η (fun j => Z j ω)}).toReal
        ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      _ = δ := ENNReal.toReal_ofReal hδ0.le
  -- finite running time forces an optimal output
  have hgood : {ω | linSteps P η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)} ⊆
      {ω | (∃ y, linOutput P η (fun j => Z j ω) = some y ∧ P.eval y = Hmin P.eval) ∧
        linSteps P η (fun j => Z j ω) ≤ ENNReal.ofReal (2 ^ ((1 - min γ (h (qEta k η))) * n +
          (fun n => f0 n + ind n) n) / δ)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    refine ⟨?_, hω⟩
    have hacc : ∃ j, rsAccepts (thresholdSet P.eval η) (fun x => ball x (rNs k n η))
        (fun y => decide (P.eval y = Hmin P.eval)) (Z j ω) := by
      by_contra hno
      push_neg at hno
      have htop : linSteps P η (fun j => Z j ω) = ⊤ := by
        unfold linSteps rsSteps
        apply eq_top_iff.mpr
        calc (⊤ : ℝ≥0∞) = ∑' _j : ℕ, (1 : ℝ≥0∞) :=
              (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
          _ ≤ _ := by
            apply ENNReal.tsum_le_tsum
            intro j
            rw [if_pos (fun i _ => hno i)]
            exact le_self_add
      rw [htop] at hω
      exact absurd hω (by simp)
    unfold linOutput rsOutput
    rw [dif_pos hacc]
    refine ⟨_, rfl, ?_⟩
    have hspec := Classical.choose_spec (Nat.find_spec hacc).2
    exact of_decide_eq_true hspec.2
  have hcompl : Pr.real {ω | linSteps P η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)}ᶜ ≤ δ := by
    refine le_trans (measureReal_mono ?_) hbad
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω ⊢
    exact hω.le
  have hfin : 1 - δ ≤ Pr.real {ω | linSteps P η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)} := by
    have h1 : Pr.real ({ω | linSteps P η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)} ∪
        {ω | linSteps P η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)}ᶜ)
        ≤ Pr.real {ω | linSteps P η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)} +
          Pr.real {ω | linSteps P η (fun j => Z j ω) ≤ ENNReal.ofReal (B / δ)}ᶜ :=
      measureReal_union_le _ _
    rw [Set.union_compl_self, probReal_univ] at h1
    linarith
  exact hfin.trans (measureReal_mono hgood)
