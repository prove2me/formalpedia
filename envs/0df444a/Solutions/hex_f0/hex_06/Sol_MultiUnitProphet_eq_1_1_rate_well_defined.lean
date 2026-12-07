-- Prove2me | solution 1 for MultiUnitProphet.eq_1_1_rate_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:22:56.432021+00:00
-- url     : https://prove2.me/submissions/190d47ca-15c1-4e2e-ae15-1916bc0b7942

import Mathlib
import Definitions.hex_e8.hex_c2.Def_MultiUnitProphet_Poisson

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MultiUnitProphet.EqOneOne

/-- Poisson pmf `e^{-x} x^j / j!`. -/
noncomputable def P (j : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * x ^ j / (j.factorial : ℝ)

/-- `P[X ≤ n - 1]`. -/
noncomputable def D (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, P j x

/-- `Σ_{i<k} D_{i+1}(x) = Σ_{j<k} (k - j) P_j(x)`. -/
noncomputable def F (k : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range k, D (i + 1) x

lemma P_pos (j : ℕ) {x : ℝ} (hx : 0 < x) : 0 < P j x := by
  unfold P; positivity

lemma hasDerivAt_P_zero (x : ℝ) : HasDerivAt (P 0) (-P 0 x) x := by
  have h := ((hasDerivAt_neg x).exp)
  unfold P
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  convert h using 1; ring

lemma hasDerivAt_P_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (P (n + 1)) (P n x - P (n + 1) x) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y) * y ^ (n + 1) / ((n + 1).factorial : ℝ))
      ((Real.exp (-x) * -1 * x ^ (n + 1) + Real.exp (-x) * (((n + 1 : ℕ) : ℝ) * x ^ n)) /
        ((n + 1).factorial : ℝ)) x := by
    have := (((hasDerivAt_neg x).exp).mul (hasDerivAt_pow (n + 1) x)).div_const
      ((n + 1).factorial : ℝ)
    simpa using this
  refine h.congr_deriv ?_
  unfold P
  rw [Nat.factorial_succ]; push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma hasDerivAt_D (m : ℕ) (x : ℝ) : HasDerivAt (D (m + 1)) (-P m x) x := by
  induction m with
  | zero =>
    have : D 1 = P 0 := by funext y; simp [D]
    rw [this]; exact hasDerivAt_P_zero x
  | succ n ih =>
    have : D (n + 2) = fun y => D (n + 1) y + P (n + 1) y := by
      funext y; simp [D, Finset.sum_range_succ]
    rw [this]
    exact (ih.add (hasDerivAt_P_succ n x)).congr_deriv (by ring)

lemma continuous_D (n : ℕ) : Continuous (D n) := by
  unfold D P; fun_prop

lemma D_strictAntiOn (m : ℕ) : StrictAntiOn (D (m + 1)) (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_D _).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_D m x).deriv]
  linarith [P_pos m (show 0 < x from hx)]

lemma F_strictAntiOn (k : ℕ) (hk : 1 ≤ k) : StrictAntiOn (F k) (Set.Ici 0) := by
  intro a ha b hb hab
  apply Finset.sum_lt_sum_of_nonempty
  · exact ⟨0, Finset.mem_range.mpr hk⟩
  · intro i _; exact D_strictAntiOn i ha hb hab

lemma D_zero_val (n : ℕ) (hn : 1 ≤ n) : D n 0 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold D P
  rw [Finset.sum_range_succ']
  simp

lemma tendsto_D (n : ℕ) : Tendsto (D n) atTop (𝓝 0) := by
  unfold D
  rw [show (0 : ℝ) = ∑ j ∈ Finset.range n, (0 : ℝ) by simp]
  apply tendsto_finsetSum
  intro j _
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j.factorial : ℝ)
  rw [zero_div] at h
  refine h.congr (fun x => ?_)
  unfold P; ring

lemma sum_coef (k : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range k, ((k : ℝ) - j) * P j x = F k x := by
  induction k with
  | zero => simp [F]
  | succ n ih =>
    have e1 : ∑ j ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ) - j) * P j x
        = ∑ j ∈ Finset.range (n + 1), (((n : ℝ) - j) * P j x + P j x) :=
      Finset.sum_congr rfl (fun j _ => by push_cast; ring)
    rw [e1, Finset.sum_add_distrib, Finset.sum_range_succ (fun j => ((n : ℝ) - j) * P j x), ih]
    unfold F D
    rw [Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (i + 1), P j x) n]
    ring

lemma expMinPois_eq (k : ℕ) (x : ℝ) :
    HiringLP.SimLower.expMinPois x k = k - F k x := by
  have hexp : HasSum (fun j : ℕ => P j x) 1 := by
    have h := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x :
      HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x)).mul_left (Real.exp (-x))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    refine h.congr_fun (fun j => ?_)
    unfold P; ring
  have h1 := hexp.mul_left (k : ℝ)
  have h2 : HasSum (fun j : ℕ => ((k : ℝ) - min (j : ℝ) k) * P j x)
      (∑ j ∈ Finset.range k, ((k : ℝ) - min (j : ℝ) k) * P j x) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have : min (j : ℝ) k = k := min_eq_right (by exact_mod_cast hj)
    rw [this]; ring
  have h3 : ∑ j ∈ Finset.range k, ((k : ℝ) - min (j : ℝ) k) * P j x = F k x := by
    rw [← sum_coef]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [min_eq_left (by exact_mod_cast hj.le)]
  rw [h3] at h2
  rw [mul_one] at h1
  have h4 := h1.sub h2
  unfold HiringLP.SimLower.expMinPois
  rw [← h4.tsum_eq]
  congr 1; funext j
  unfold P; ring

lemma deltaPois_eq (k : ℕ) (lam : ℝ≥0) : deltaPois k lam = D k lam := rfl

lemma muPois_eq (k : ℕ) (hk : 1 ≤ k) (lam : ℝ≥0) : muPois k lam = 1 - F k lam / k := by
  unfold muPois
  rw [expMinPois_eq]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp

end MultiUnitProphet.EqOneOne

open MultiUnitProphet MultiUnitProphet.EqOneOne in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    StrictMono (muPois k) ∧ muPois k 0 = 0 ∧ Tendsto (muPois k) atTop (𝓝 1) ∧
    StrictAnti (deltaPois k) ∧ deltaPois k 0 = 1 ∧ Tendsto (deltaPois k) atTop (𝓝 0) ∧
    ∃! lam : ℝ≥0, deltaPois k lam = muPois k lam := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hkpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcoe : Tendsto (fun lam : ℝ≥0 => (lam : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hF0 : F (m + 1) 0 = (m + 1 : ℕ) := by
    unfold F
    rw [Finset.sum_congr rfl (fun i _ => D_zero_val (i + 1) (by omega))]
    simp
  have hFlim : Tendsto (F (m + 1)) atTop (𝓝 0) := by
    unfold F
    rw [show (0 : ℝ) = ∑ i ∈ Finset.range (m + 1), (0 : ℝ) by simp]
    exact tendsto_finsetSum _ (fun i _ => tendsto_D (i + 1))
  -- g = δ - µ on ℝ
  set g : ℝ → ℝ := fun x => D (m + 1) x - (1 - F (m + 1) x / ((m + 1 : ℕ) : ℝ)) with hg
  have hgcont : Continuous g := by
    have : Continuous (F (m + 1)) := by
      unfold F; exact continuous_finsetSum _ (fun i _ => continuous_D _)
    exact (continuous_D _).sub (continuous_const.sub (this.div_const _))
  have hganti : StrictAntiOn g (Set.Ici 0) := by
    intro a ha b hb hab
    have h1 := D_strictAntiOn m ha hb hab
    have h2 := F_strictAntiOn (m + 1) (by omega) ha hb hab
    have h3 : F (m + 1) b / ((m + 1 : ℕ) : ℝ) < F (m + 1) a / ((m + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right h2 hkpos
    simp only [hg]; linarith
  have hgeq : ∀ lam : ℝ≥0, deltaPois (m + 1) lam - muPois (m + 1) lam = g lam := by
    intro lam; rw [deltaPois_eq, muPois_eq _ (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [muPois_eq _ (by omega), muPois_eq _ (by omega)]
    have h2 := F_strictAntiOn (m + 1) (by omega) a.coe_nonneg b.coe_nonneg (show (a : ℝ) < b from hab)
    have h3 := div_lt_div_of_pos_right h2 hkpos
    linarith
  · rw [muPois_eq _ (by omega)]; simp only [NNReal.coe_zero, hF0]; field_simp; ring
  · have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hFlim.comp hcoe).div_const ((m + 1 : ℕ) : ℝ)))
    simp only [zero_div, sub_zero] at this
    refine this.congr (fun lam => ?_)
    rw [muPois_eq _ (by omega)]; rfl
  · intro a b hab
    exact D_strictAntiOn m a.coe_nonneg b.coe_nonneg (show (a : ℝ) < b from hab)
  · rw [deltaPois_eq]; exact D_zero_val _ (by omega)
  · exact (tendsto_D (m + 1)).comp hcoe
  · have hg0 : g 0 = 1 := by
      simp only [hg, hF0, D_zero_val _ (show 1 ≤ m + 1 by omega)]
      field_simp; ring
    have hglim : Tendsto g atTop (𝓝 (-1)) := by
      have := (tendsto_D (m + 1)).sub ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hFlim.div_const ((m + 1 : ℕ) : ℝ)))
      simp only [zero_div, sub_zero, zero_sub] at this
      exact this
    obtain ⟨x0, hx0⟩ := (hglim.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).exists_forall_of_atTop
    set b := max x0 0 with hb
    have hb0 : 0 ≤ b := le_max_right _ _
    have hgb : g b < 0 := hx0 b (le_max_left _ _)
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hb0 hgcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g b) (g 0) by rw [hg0]; constructor <;> linarith)
    let l : ℝ≥0 := ⟨x, hx.1⟩
    have hl : (l : ℝ) = x := rfl
    refine ⟨l, ?_, ?_⟩
    · have := hgeq l
      rw [hl, hgx] at this
      linarith
    · intro y hy
      have h1 : g y = 0 := by rw [← hgeq y, hy, sub_self]
      apply NNReal.eq
      rw [hl]
      exact hganti.injOn y.coe_nonneg hx.1 (h1.trans hgx.symm)
