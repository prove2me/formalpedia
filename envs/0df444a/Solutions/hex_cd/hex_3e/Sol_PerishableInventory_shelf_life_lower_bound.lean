-- Prove2me | solution 1 for PerishableInventory.shelf_life_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:17.114384+00:00
-- url     : https://prove2.me/submissions/15745e2c-5cef-4123-92f3-a2b13d6a0328

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_86.hex_b8.Thm_PerishableInventory_demandEnv_nonempty
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory
open Classical

/-! Proof of `shelf_life_lower_bound` (eq. (11), Steps 3 and 4 of the proof of Theorem 2 of
"A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems"). For large `m` take
the law `(1 - q) δ_1 + q ε δ_v + q (1 - ε) δ_0` with `v = (1 - ε)/(m ε)` and
`(p + h)(ρ - q) = w (1 - q) q^m`. Expectations of products of single-date functions factor
(`slb_block`). Lower bound on `C_1`: by the packing recursion, the windows chosen in runs of low
demands (last window, or first window after `ℓ < K` leading zeros) bound `P_n(s)` from below
(`slb_pack_lower`, `slb_menu_lower`). Upper bound on `C*`: the adaptive targets `slb_y` keep the
surplus rising inside short runs, so the expiry is covered by the last-window charges plus long
runs (`slb_pack_upper`, `slb_opt_upper`), with a Chernoff bound for the excess. The asymptotics
are in `slb_choose_eps`, `slb_chernoff_real`, `slb_final_real` and `slb_per_m`. -/

lemma slb_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

lemma slb_D_meas_le {μ : Measure ℝ} (S : DemandEnv μ) (t s : ℕ) (hts : t < s) :
    Measurable[S.𝓕 s] (S.D t) :=
  (S.meas t).mono (S.𝓕.mono (by omega)) le_rfl

/-- `E[G f(D_t)] = E[G] ∫ f dμ` for `𝓕_t`-measurable `G`. -/
lemma slb_peel {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (t : ℕ) (G : S.Ω → ℝ)
    (hG : Measurable[S.𝓕 t] G) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω, G ω * f (S.D t ω) ∂S.P = (∫ ω, G ω ∂S.P) * ∫ x, f x ∂μ := by
  have hGm : Measurable G := hG.mono (S.𝓕.le t) le_rfl
  have hfD : Measurable (fun ω => f (S.D t ω)) := hf.comp (slb_D_meas S t)
  have hfDc : Measurable[MeasurableSpace.comap (S.D t) inferInstance] (fun ω => f (S.D t ω)) :=
    hf.comp (comap_measurable (S.D t))
  have hind : IndepFun G (fun ω => f (S.D t ω)) S.P := by
    have h1 : Indep (MeasurableSpace.comap (fun ω => f (S.D t ω)) inferInstance)
        (MeasurableSpace.comap G inferInstance) S.P :=
      indep_of_indep_of_le_right (indep_of_indep_of_le_left (S.indep t) hfDc.comap_le)
        hG.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  rw [hind.integral_fun_mul_eq_mul_integral hGm.aestronglyMeasurable hfD.aestronglyMeasurable]
  congr 1
  have h2 := integral_map (μ := S.P) (slb_D_meas S t).aemeasurable
    (hf.aestronglyMeasurable (μ := S.P.map (S.D t)))
  rw [S.law t] at h2
  exact h2.symm

/-- Product formula for a block of demands after an `𝓕_a`-measurable factor. -/
lemma slb_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (a : ℕ)
    (G : S.Ω → ℝ) (hG : Measurable[S.𝓕 a] G) (f : ℕ → ℝ → ℝ) (hf : ∀ u, Measurable (f u))
    (L : ℕ) :
    ∫ ω, G ω * ∏ u ∈ Finset.range L, f u (S.D (a + u) ω) ∂S.P
      = (∫ ω, G ω ∂S.P) * ∏ u ∈ Finset.range L, ∫ x, f u x ∂μ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hmeas : Measurable[S.𝓕 (a + L)]
        (fun ω => G ω * ∏ u ∈ Finset.range L, f u (S.D (a + u) ω)) := by
      refine (hG.mono (S.𝓕.mono (by omega)) le_rfl).mul ?_
      refine Finset.measurable_prod _ (fun u hu => ?_)
      have hu' : u < L := Finset.mem_range.1 hu
      exact (hf u).comp (slb_D_meas_le S (a + u) (a + L) (by omega))
    have h := slb_peel S (a + L) _ hmeas (f L) (hf L)
    simp only [Finset.prod_range_succ, ← mul_assoc]
    rw [h, ih]

/-! ## The three-point law -/

noncomputable def slb_mu (a b c v : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac 1 + ENNReal.ofReal b • Measure.dirac v
    + ENNReal.ofReal c • Measure.dirac 0

lemma slb_mu_integrable (a b c v : ℝ) (f : ℝ → ℝ) : Integrable f (slb_mu a b c v) := by
  unfold slb_mu
  refine ((Integrable.smul_measure ?_ ENNReal.ofReal_ne_top).add_measure
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)).add_measure
    (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top) <;>
  exact integrable_dirac enorm_lt_top

lemma slb_mu_integral (a b c v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (f : ℝ → ℝ) :
    ∫ x, f x ∂(slb_mu a b c v) = a * f 1 + b * f v + c * f 0 := by
  have i1 : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac enorm_lt_top
  have i2 : Integrable f (Measure.dirac v) := integrable_dirac enorm_lt_top
  have i3 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac enorm_lt_top
  unfold slb_mu
  rw [integral_add_measure ((i1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (i2.smul_measure ENNReal.ofReal_ne_top)) (i3.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (i1.smul_measure ENNReal.ofReal_ne_top)
      (i2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hc]
  simp only [smul_eq_mul]

lemma slb_mu_prob (a b c v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    IsProbabilityMeasure (slb_mu a b c v) := by
  constructor
  unfold slb_mu
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (by linarith) hc, habc,
    ENNReal.ofReal_one]

lemma slb_mu_Iio (a b c v : ℝ) (hv : 0 ≤ v) : slb_mu a b c v (Set.Iio 0) = 0 := by
  unfold slb_mu
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio,
    Measure.dirac_apply' _ measurableSet_Iio]
  have h1 : (1 : ℝ) ∉ Set.Iio 0 := by simp
  have h2 : v ∉ Set.Iio 0 := by simp; linarith
  have h3 : (0 : ℝ) ∉ Set.Iio 0 := by simp
  rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
  simp
/-! ## Pathwise objects -/

/-- Term `l` of the adaptive target in period `t`. -/
noncomputable def slb_a (v : ℝ) (d : ℕ → ℝ) (t l : ℕ) : ℝ :=
  if l + 1 ≤ t then (if ∀ u ≤ l, d (t - 1 - u) < 1 then v - d (t - 1 - l) else 0) else 0

/-- The adaptive target, clamped to `[1 - k v, 1]`. -/
noncomputable def slb_y (k : ℕ) (v : ℝ) (d : ℕ → ℝ) (t : ℕ) : ℝ :=
  max (1 - k * v) (min 1 (1 - k * v + ∑ l ∈ Finset.range k, slb_a v d t l))

/-- Lifetime demand of window `i`. -/
noncomputable def slb_Z (m : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range m, d (i + j)

/-- Dates `j, ..., j + L - 1` are low. -/
def slb_AL (d : ℕ → ℝ) (j L : ℕ) : Prop := ∀ u < L, d (j + u) < 1

/-- `c` starts the last window of a run. -/
def slb_LS (m : ℕ) (d : ℕ → ℝ) (c : ℕ) : Prop := slb_AL d c m ∧ ¬ d (c + m) < 1

/-- Charge of date `c` for the adaptive policy. -/
noncomputable def slb_Phi (m k : ℕ) (v : ℝ) (d : ℕ → ℝ) (c : ℕ) : ℝ :=
  (if slb_LS m d c then max 0 (slb_y k v d c - slb_Z m d c) else 0)
    + (if slb_AL d (c - (k + 1)) (m + k + 1) then 1 else 0)

lemma slb_Phi_nonneg (m k : ℕ) (v : ℝ) (d : ℕ → ℝ) (c : ℕ) : 0 ≤ slb_Phi m k v d c := by
  unfold slb_Phi
  apply add_nonneg
  · split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · split_ifs <;> norm_num

lemma slb_y_le (k : ℕ) (v : ℝ) (hkv0 : 0 ≤ k * v) (d : ℕ → ℝ) (t : ℕ) : slb_y k v d t ≤ 1 :=
  max_le (by linarith) (min_le_left _ _)

lemma slb_y_ge (k : ℕ) (v : ℝ) (d : ℕ → ℝ) (t : ℕ) : 1 - k * v ≤ slb_y k v d t :=
  le_max_left _ _

lemma slb_a_bounds (v : ℝ) (d : ℕ → ℝ) (hd0 : ∀ t, 0 ≤ d t) (hdv : ∀ t, d t < 1 → d t ≤ v)
    (hv : 0 ≤ v) (t l : ℕ) : 0 ≤ slb_a v d t l ∧ slb_a v d t l ≤ v := by
  unfold slb_a
  split_ifs with h1 h2
  · have := h2 l le_rfl
    have := hdv _ this
    have := hd0 (t - 1 - l)
    constructor <;> linarith
  · exact ⟨le_rfl, hv⟩
  · exact ⟨le_rfl, hv⟩

lemma slb_y_eq (k : ℕ) (v : ℝ) (d : ℕ → ℝ) (hd0 : ∀ t, 0 ≤ d t)
    (hdv : ∀ t, d t < 1 → d t ≤ v) (hv : 0 ≤ v) (t : ℕ) :
    slb_y k v d t = 1 - k * v + ∑ l ∈ Finset.range k, slb_a v d t l := by
  have h0 : 0 ≤ ∑ l ∈ Finset.range k, slb_a v d t l :=
    Finset.sum_nonneg (fun l _ => (slb_a_bounds v d hd0 hdv hv t l).1)
  have h1 : ∑ l ∈ Finset.range k, slb_a v d t l ≤ k * v := by
    calc ∑ l ∈ Finset.range k, slb_a v d t l ≤ ∑ l ∈ Finset.range k, v :=
          Finset.sum_le_sum (fun l _ => (slb_a_bounds v d hd0 hdv hv t l).2)
      _ = k * v := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold slb_y
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The shift identity of the adaptive target inside a short run. -/
lemma slb_y_shift (k : ℕ) (hk1 : 1 ≤ k) (v : ℝ) (d : ℕ → ℝ) (hd0 : ∀ t, 0 ≤ d t)
    (hdv : ∀ t, d t < 1 → d t ≤ v) (hv : 0 ≤ v) (j : ℕ) (hj : d j < 1)
    (hnot : ¬ (k ≤ j ∧ ∀ u < k, d (j - 1 - u) < 1)) :
    slb_y k v d (j + 1) = slb_y k v d j + (v - d j) := by
  rw [slb_y_eq k v d hd0 hdv hv, slb_y_eq k v d hd0 hdv hv]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ' (fun l => slb_a v d (j + 1) l), Finset.sum_range_succ]
  have h0 : slb_a v d (j + 1) 0 = v - d j := by
    unfold slb_a
    rw [if_pos (by omega), if_pos]
    · congr 2
    · intro u hu
      have : u = 0 := by omega
      subst this
      simpa using hj
  have hsucc : ∀ l, slb_a v d (j + 1) (l + 1) = slb_a v d j l := by
    intro l
    unfold slb_a
    by_cases hl : l + 1 ≤ j
    · rw [if_pos (by omega), if_pos hl]
      have hiff : (∀ u ≤ l + 1, d (j + 1 - 1 - u) < 1) ↔ (∀ u ≤ l, d (j - 1 - u) < 1) := by
        constructor
        · intro H u hu
          have := H (u + 1) (by omega)
          rwa [show j + 1 - 1 - (u + 1) = j - 1 - u by omega] at this
        · intro H u hu
          rcases Nat.eq_zero_or_pos u with h | h
          · subst h; simpa using hj
          · have := H (u - 1) (by omega)
            rwa [show j - 1 - (u - 1) = j + 1 - 1 - u by omega] at this
      by_cases hc : ∀ u ≤ l, d (j - 1 - u) < 1
      · rw [if_pos (hiff.2 hc), if_pos hc, show j + 1 - 1 - (l + 1) = j - 1 - l by omega]
      · rw [if_neg (fun h => hc (hiff.1 h)), if_neg hc]
    · rw [if_neg (by omega), if_neg hl]
  have hlast : slb_a v d j k' = 0 := by
    unfold slb_a
    by_cases hl : k' + 1 ≤ j
    · rw [if_pos hl, if_neg]
      intro H
      exact hnot ⟨by omega, fun u hu => H u (by omega)⟩
    · rw [if_neg hl]
  simp only [hsucc, h0, hlast]
  push_cast
  ring

lemma slb_Z_succ (m : ℕ) (d : ℕ → ℝ) (j : ℕ) :
    slb_Z m d (j + 1) + d j = slb_Z m d j + d (j + m) := by
  unfold slb_Z
  have h1 := Finset.sum_range_succ (fun u => d (j + u)) m
  have h2 := Finset.sum_range_succ' (fun u => d (j + u)) m
  have h3 : ∑ u ∈ Finset.range m, d (j + (u + 1)) = ∑ u ∈ Finset.range m, d (j + 1 + u) :=
    Finset.sum_congr rfl (fun u _ => by rw [show j + (u + 1) = j + 1 + u by omega])
  rw [h3, add_zero] at h2
  linarith

lemma slb_Z_nonneg (m : ℕ) (d : ℕ → ℝ) (hd0 : ∀ t, 0 ≤ d t) (i : ℕ) : 0 ≤ slb_Z m d i :=
  Finset.sum_nonneg (fun j _ => hd0 _)

/-- The key local bound: a window's surplus is covered by the charges of its dates. -/
lemma slb_local (m k : ℕ) (v : ℝ) (hk1 : 1 ≤ k) (hkm : k + 2 ≤ m) (hv : 0 ≤ v)
    (d : ℕ → ℝ) (hd0 : ∀ t, 0 ≤ d t) (hdv : ∀ t, d t < 1 → d t ≤ v) (i : ℕ) :
    windowSurplus m d (slb_y k v d) i ≤ ∑ j ∈ Finset.range m, slb_Phi m k v d (i + j) := by
  have hkv0 : 0 ≤ (k : ℝ) * v := mul_nonneg (Nat.cast_nonneg k) hv
  have hsurp : ∀ t, windowSurplus m d (slb_y k v d) t = slb_y k v d t - slb_Z m d t := by
    intro t; rfl
  have hPhi0 : ∀ c, 0 ≤ slb_Phi m k v d c := slb_Phi_nonneg m k v d
  have hsum_ge : ∀ c, i ≤ c → c < i + m → slb_Phi m k v d c
      ≤ ∑ j ∈ Finset.range m, slb_Phi m k v d (i + j) := by
    intro c hc1 hc2
    have := Finset.single_le_sum (f := fun j => slb_Phi m k v d (i + j))
      (fun j _ => hPhi0 _) (Finset.mem_range.2 (show c - i < m by omega))
    simpa [show i + (c - i) = c by omega] using this
  rw [hsurp]
  by_cases hA : ∀ u < m, d (i + u) < 1
  · by_cases hB : ∃ j0, j0 ≤ i ∧ i ≤ j0 + k + 1 ∧ slb_AL d j0 (m + k + 1)
    · obtain ⟨j0, h1, h2, h3⟩ := hB
      have hc := hsum_ge (j0 + k + 1) (by omega) (by omega)
      have hP : 1 ≤ slb_Phi m k v d (j0 + k + 1) := by
        unfold slb_Phi
        rw [show j0 + k + 1 - (k + 1) = j0 by omega, if_pos h3]
        have : 0 ≤ (if slb_LS m d (j0 + k + 1) then
            max 0 (slb_y k v d (j0 + k + 1) - slb_Z m d (j0 + k + 1)) else 0) := by
          split_ifs
          · exact le_max_left _ _
          · exact le_rfl
        linarith
      have := slb_y_le k v hkv0 d i
      have := slb_Z_nonneg m d hd0 i
      linarith
    · -- a high date in `[i + m, i + m + k]`
      have hE : ∃ e, i + m ≤ e ∧ ¬ d e < 1 := by
        by_contra hcon
        push Not at hcon
        apply hB
        refine ⟨i, le_rfl, by omega, fun u hu => ?_⟩
        by_cases hu' : u < m
        · exact hA u hu'
        · exact hcon (i + u) (by omega)
      have hE' : ∃ e, i + m ≤ e ∧ e ≤ i + m + k ∧ ¬ d e < 1 := by
        by_contra hcon
        push Not at hcon
        apply hB
        refine ⟨i, le_rfl, by omega, fun u hu => ?_⟩
        by_cases hu' : u < m
        · exact hA u hu'
        · exact hcon (i + u) (by omega) (by omega)
      let e := Nat.find hE
      have he1 : i + m ≤ e := (Nat.find_spec hE).1
      have he2 : ¬ d e < 1 := (Nat.find_spec hE).2
      have he3 : e ≤ i + m + k := by
        obtain ⟨e', h1, h2, h3⟩ := hE'
        exact (Nat.find_min' hE ⟨h1, h3⟩).trans h2
      have hlow : ∀ t, i ≤ t → t < e → d t < 1 := by
        intro t ht1 ht2
        by_cases ht : t < i + m
        · have := hA (t - i) (by omega)
          rwa [show i + (t - i) = t by omega] at this
        · by_contra hcon
          exact Nat.find_min hE ht2 ⟨by omega, hcon⟩
      set c := e - m with hc_def
      have hLS : slb_LS m d c := by
        refine ⟨fun u hu => hlow (c + u) (by omega) (by omega), ?_⟩
        rw [show c + m = e by omega]; exact he2
      -- the surplus rises along the run
      have hstep : ∀ j, i ≤ j → j < c →
          slb_y k v d j - slb_Z m d j ≤ slb_y k v d (j + 1) - slb_Z m d (j + 1) := by
        intro j hj1 hj2
        have hdj : d j < 1 := hlow j hj1 (by omega)
        have hnot : ¬ (k ≤ j ∧ ∀ u < k, d (j - 1 - u) < 1) := by
          rintro ⟨hkj, H⟩
          apply hB
          refine ⟨j - k, by omega, by omega, fun u hu => ?_⟩
          by_cases huk : u < k
          · have := H (k - 1 - u) (by omega)
            rwa [show j - 1 - (k - 1 - u) = j - k + u by omega] at this
          · exact hlow (j - k + u) (by omega) (by omega)
        have hy := slb_y_shift k hk1 v d hd0 hdv hv j hdj hnot
        have hZ := slb_Z_succ m d j
        have hjm : d (j + m) ≤ v := hdv _ (hlow (j + m) (by omega) (by omega))
        linarith
      have hmono : ∀ r, i + r ≤ c →
          slb_y k v d i - slb_Z m d i ≤ slb_y k v d (i + r) - slb_Z m d (i + r) := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          have h1 := ih (by omega)
          have h2 := hstep (i + r) (by omega) (by omega)
          rw [show i + (r + 1) = i + r + 1 by omega]
          linarith
      have h1 := hmono (c - i) (by omega)
      rw [show i + (c - i) = c by omega] at h1
      have h2 : slb_y k v d c - slb_Z m d c ≤ slb_Phi m k v d c := by
        unfold slb_Phi
        rw [if_pos hLS]
        have : 0 ≤ (if slb_AL d (c - (k + 1)) (m + k + 1) then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have := le_max_right 0 (slb_y k v d c - slb_Z m d c)
        linarith
      have h3 := hsum_ge c (by omega) (by omega)
      linarith
  · push Not at hA
    obtain ⟨u, hu, hdu⟩ := hA
    have hZ : 1 ≤ slb_Z m d i := by
      unfold slb_Z
      have := Finset.single_le_sum (f := fun j => d (i + j)) (fun j _ => hd0 _)
        (Finset.mem_range.2 hu)
      linarith
    have := slb_y_le k v hkv0 d i
    have : 0 ≤ ∑ j ∈ Finset.range m, slb_Phi m k v d (i + j) :=
      Finset.sum_nonneg (fun j _ => hPhi0 _)
    linarith

/-- Pathwise: total expiry of the adaptive targets is covered by the charges. -/
lemma slb_pack_upper (m k : ℕ) (v : ℝ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k + 2 ≤ m)
    (hv : 0 ≤ v) (d : ℕ → ℝ) (hd0 : ∀ t, 0 ≤ d t) (hdv : ∀ t, d t < 1 → d t ≤ v) (n : ℕ) :
    packing m n d (slb_y k v d) ≤ ∑ c ∈ Finset.range n, slb_Phi m k v d c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 _ n hn]
      exact Finset.sum_nonneg (fun c _ => slb_Phi_nonneg m k v d c)
    · rw [not_lt] at hn
      obtain ⟨r, rfl⟩ : ∃ r, n = r + m := ⟨n - m, by omega⟩
      rw [pr.2.1 _ (r + m) (by omega), Nat.add_sub_cancel]
      apply max_le
      · calc packing m (r + m - 1) d (slb_y k v d)
            ≤ ∑ c ∈ Finset.range (r + m - 1), slb_Phi m k v d c := ih _ (by omega)
          _ ≤ ∑ c ∈ Finset.range (r + m), slb_Phi m k v d c :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
              (fun c _ _ => slb_Phi_nonneg m k v d c)
      · calc packing m r d (slb_y k v d) + windowSurplus m d (slb_y k v d) r
            ≤ ∑ c ∈ Finset.range r, slb_Phi m k v d c
                + ∑ j ∈ Finset.range m, slb_Phi m k v d (r + j) :=
              add_le_add (ih r (by omega)) (slb_local m k v hk1 hkm hv d hd0 hdv r)
          _ = ∑ c ∈ Finset.range (r + m), slb_Phi m k v d c :=
            (Finset.sum_range_add _ _ _).symm

/-! ## Pathwise lower bound for a constant target -/

/-- Run ending at `c + m` begins, right after a high date, with `ℓ` zero demands. -/
def slb_Mod (d : ℕ → ℝ) (c ℓ : ℕ) : Prop :=
  ℓ + 1 ≤ c ∧ ¬ d (c - ℓ - 1) < 1 ∧ ∀ u < ℓ, d (c - ℓ + u) = 0

/-- Surplus of the window chosen for the run whose last window starts at `c`. -/
noncomputable def slb_phi (m K : ℕ) (s : ℝ) (d : ℕ → ℝ) (c : ℕ) : ℝ :=
  if slb_LS m d c then (s - slb_Z m d c) + ∑ ℓ ∈ Finset.range K,
    (if slb_Mod d c ℓ then slb_Z m d c - slb_Z m d (c - ℓ) else 0) else 0

lemma slb_Mod_unique (d : ℕ → ℝ) (c ℓ ℓ' : ℕ) (h : slb_Mod d c ℓ) (h' : slb_Mod d c ℓ') :
    ℓ = ℓ' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h'.2.2 (ℓ' - ℓ - 1) (by omega)
    rw [show c - ℓ' + (ℓ' - ℓ - 1) = c - ℓ - 1 by have := h'.1; omega] at this
    exact h.2.1 (by rw [this]; norm_num)
  · have := h.2.2 (ℓ - ℓ' - 1) (by omega)
    rw [show c - ℓ + (ℓ - ℓ' - 1) = c - ℓ' - 1 by have := h.1; omega] at this
    exact h'.2.1 (by rw [this]; norm_num)

lemma slb_pack_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) : 0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

lemma slb_pack_mono (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n r : ℕ) :
    packing m n d y ≤ packing m (n + r) d y := by
  induction r with
  | zero => simp
  | succ r ih =>
    have pr := packing_recursion m hm d
    refine ih.trans ?_
    by_cases hn : n + (r + 1) < m
    · rw [pr.1 y _ (by omega), pr.1 y _ hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y _ hn, show n + (r + 1) - 1 = n + r by omega]
      exact le_max_left _ _

/-- Pathwise: the chosen windows give a lower bound on the packing. -/
lemma slb_pack_lower (m K : ℕ) (hm : 1 ≤ m) (s : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    ∑ c ∈ Finset.range (n - m), slb_phi m K s d c ≤ packing m n d (fun _ => s) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n ≤ m
    · rw [show n - m = 0 by omega, Finset.sum_range_zero]
      exact slb_pack_nonneg m hm d _ n
    · obtain ⟨c, rfl⟩ : ∃ c, n = c + m + 1 := ⟨n - m - 1, by omega⟩
      rw [show c + m + 1 - m = c + 1 by omega, Finset.sum_range_succ]
      have hprev : ∑ c' ∈ Finset.range c, slb_phi m K s d c'
          ≤ packing m (c + m) d (fun _ => s) := by
        have := ih (c + m) (by omega)
        rwa [show c + m - m = c by omega] at this
      have hmono : packing m (c + m) d (fun _ => s) ≤ packing m (c + m + 1) d (fun _ => s) :=
        slb_pack_mono m hm d _ (c + m) 1
      by_cases hLS : slb_LS m d c
      · obtain ⟨σ, hσc, hσlow, hφ⟩ : ∃ σ, σ ≤ c ∧ (∀ t, σ ≤ t → t < c + m → d t < 1) ∧
            slb_phi m K s d c = windowSurplus m d (fun _ => s) σ := by
          by_cases hM : ∃ ℓ ∈ Finset.range K, slb_Mod d c ℓ
          · obtain ⟨ℓ, hℓK, hMod⟩ := hM
            refine ⟨c - ℓ, by omega, fun t ht1 ht2 => ?_, ?_⟩
            · by_cases htc : t < c
              · have := hMod.2.2 (t - (c - ℓ)) (by omega)
                rw [show c - ℓ + (t - (c - ℓ)) = t by omega] at this
                rw [this]; norm_num
              · have := hLS.1 (t - c) (by omega)
                rwa [show c + (t - c) = t by omega] at this
            · unfold slb_phi
              rw [if_pos hLS, Finset.sum_eq_single ℓ]
              · rw [if_pos hMod]
                show _ = s - slb_Z m d (c - ℓ)
                ring
              · intro ℓ' _ hne
                rw [if_neg (fun h' => hne (slb_Mod_unique d c ℓ ℓ' hMod h').symm)]
              · intro h; exact absurd hℓK h
          · refine ⟨c, le_rfl, fun t ht1 ht2 => ?_, ?_⟩
            · have := hLS.1 (t - c) (by omega)
              rwa [show c + (t - c) = t by omega] at this
            · unfold slb_phi
              rw [if_pos hLS, Finset.sum_eq_zero]
              · show _ = s - slb_Z m d c
                ring
              · intro ℓ hℓ
                rw [if_neg (fun h' => hM ⟨ℓ, hℓ, h'⟩)]
        have hzero : ∀ c' ∈ Finset.Ico (σ - m) c, slb_phi m K s d c' = 0 := by
          intro c' hc'
          rw [Finset.mem_Ico] at hc'
          unfold slb_phi
          rw [if_neg]
          rintro ⟨_, hhigh⟩
          exact hhigh (hσlow (c' + m) (by omega) (by omega))
        have hsplit : ∑ c' ∈ Finset.range c, slb_phi m K s d c'
            = ∑ c' ∈ Finset.range (σ - m), slb_phi m K s d c' := by
          rw [← Finset.sum_range_add_sum_Ico _ (show σ - m ≤ c by omega),
            Finset.sum_eq_zero hzero, add_zero]
        have hIH := ih σ (by omega)
        have hrec : packing m σ d (fun _ => s) + windowSurplus m d (fun _ => s) σ
            ≤ packing m (σ + m) d (fun _ => s) := by
          rw [pr.2.1 _ (σ + m) (by omega), Nat.add_sub_cancel]
          exact le_max_right _ _
        have hmono2 : packing m (σ + m) d (fun _ => s) ≤ packing m (c + m + 1) d (fun _ => s) := by
          have := slb_pack_mono m hm d (fun _ => s) (σ + m) (c + m + 1 - (σ + m))
          rwa [show σ + m + (c + m + 1 - (σ + m)) = c + m + 1 by omega] at this
        rw [hsplit, hφ]
        linarith
      · have : slb_phi m K s d c = 0 := by unfold slb_phi; rw [if_neg hLS]
        rw [this, add_zero]
        linarith

/-! ## FIFO dynamics: nonnegativity and the stock stays below one -/

lemma slb_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    simp only [preInv, ageStock]
    split_ifs
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih _) (le_max_left _ _)
      · exact ih _
    · exact le_rfl

lemma slb_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k := by
  unfold postInv postOrder
  split_ifs
  · exact add_nonneg (slb_preInv_nonneg m d y t k) (le_max_left _ _)
  · exact slb_preInv_nonneg m d y t k

lemma slb_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (slb_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma slb_sum_postOrder (m : ℕ) (hm : 1 ≤ m) (x : ℕ → ℝ) (r : ℝ) :
    ∑ k ∈ Finset.range m, postOrder m x r k = max (∑ k ∈ Finset.range m, x k) r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : ∀ k ∈ Finset.range m', postOrder (m' + 1) x r k = x k := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold postOrder
    rw [if_neg (by omega)]
  have h2 : postOrder (m' + 1) x r m' = x m' + max 0 (r - ∑ j ∈ Finset.range (m' + 1), x j) := by
    unfold postOrder
    rw [if_pos (by omega)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, h2]
  set T := ∑ j ∈ Finset.range (m' + 1), x j with hT
  have hT' : T = ∑ k ∈ Finset.range m', x k + x m' := Finset.sum_range_succ _ _
  rcases le_total r T with h | h
  · rw [max_eq_left (by linarith : r - T ≤ 0), max_eq_left h]
    linarith
  · rw [max_eq_right (by linarith : 0 ≤ r - T), max_eq_right h]
    linarith

lemma slb_sum_age (m : ℕ) (hm : 1 ≤ m) (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) (d : ℝ) :
    ∑ k ∈ Finset.range m, ageStock m v d k ≤ ∑ k ∈ Finset.range m, v k := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : ageStock (m' + 1) v d m' = 0 := by
    unfold ageStock; rw [if_neg (by omega)]
  have hle : ∀ k ∈ Finset.range m', ageStock (m' + 1) v d k ≤ v (k + 1) := by
    intro k hk
    have := Finset.mem_range.1 hk
    unfold ageStock
    rw [if_pos (by omega)]
    exact min_le_left _ _
  rw [hlast, add_zero]
  have := Finset.sum_le_sum hle
  linarith [hv 0]

lemma slb_stock_le (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (hy : ∀ t, y t ≤ 1) (t : ℕ) :
    y t ≤ stockAfterOrder m d y t ∧ stockAfterOrder m d y t ≤ 1 := by
  have hI : ∀ t, ∑ k ∈ Finset.range m, preInv m d y t k ≤ 1 := by
    intro t
    induction t with
    | zero => simp [preInv]
    | succ t ih =>
      simp only [preInv]
      refine (slb_sum_age m hm _ (fun k => slb_postInv_nonneg m d y t k) (d t)).trans ?_
      show ∑ k ∈ Finset.range m, postOrder m (preInv m d y t) (y t) k ≤ 1
      rw [slb_sum_postOrder m hm]
      exact max_le ih (hy t)
  have he : stockAfterOrder m d y t = max (∑ k ∈ Finset.range m, preInv m d y t k) (y t) :=
    slb_sum_postOrder m hm _ _
  rw [he]
  exact ⟨le_max_right _ _, max_le (hI t) (hy t)⟩

/-! ## Measurability -/

lemma slb_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma slb_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma slb_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (slb_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (slb_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

lemma slb_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    have h1 : Measurable[T.𝓕 (t + 1)]
        (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) :=
      ih.mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[T.𝓕 (t + 1)] (π.y t) :=
      (π.adapted t).mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    exact (slb_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

lemma slb_Y_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable[T.𝓕 i]
      (fun ω => stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) i) := by
  show Measurable[T.𝓕 i] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) i) (π.y i ω) k)
  exact (Finset.measurable_sum _ (fun k _ => slb_postOrder_meas m k)).comp
    ((slb_preInv_meas T π m i).prodMk (π.adapted i))

lemma slb_AL_meas (j L : ℕ) : MeasurableSet {d : ℕ → ℝ | slb_AL d j L} := by
  have e : {d : ℕ → ℝ | slb_AL d j L} = ⋂ u ∈ Finset.range L, {d | d (j + u) < 1} := by
    ext d; simp [slb_AL]
  rw [e]
  exact Finset.measurableSet_biInter _
    (fun u _ => measurableSet_lt (measurable_pi_apply _) measurable_const)

lemma slb_LS_meas (m c : ℕ) : MeasurableSet {d : ℕ → ℝ | slb_LS m d c} := by
  have e : {d : ℕ → ℝ | slb_LS m d c} = {d | slb_AL d c m} ∩ {d | d (c + m) < 1}ᶜ := by
    ext d; simp [slb_LS]
  rw [e]
  exact (slb_AL_meas c m).inter
    (measurableSet_lt (measurable_pi_apply _) measurable_const).compl

lemma slb_Mod_meas (c ℓ : ℕ) : MeasurableSet {d : ℕ → ℝ | slb_Mod d c ℓ} := by
  by_cases hc : ℓ + 1 ≤ c
  · have e : {d : ℕ → ℝ | slb_Mod d c ℓ} = {d | d (c - ℓ - 1) < 1}ᶜ ∩
        ⋂ u ∈ Finset.range ℓ, {d | d (c - ℓ + u) = 0} := by
      ext d; simp [slb_Mod, hc]
    rw [e]
    exact (measurableSet_lt (measurable_pi_apply _) measurable_const).compl.inter
      (Finset.measurableSet_biInter _
        (fun u _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const))
  · have e : {d : ℕ → ℝ | slb_Mod d c ℓ} = ∅ := by
      ext d; simp only [slb_Mod, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hc h.1
    rw [e]; exact MeasurableSet.empty

lemma slb_a_meas (v : ℝ) (t l : ℕ) : Measurable (fun d : ℕ → ℝ => slb_a v d t l) := by
  unfold slb_a
  by_cases hl : l + 1 ≤ t
  · simp only [if_pos hl]
    have e : {d : ℕ → ℝ | ∀ u ≤ l, d (t - 1 - u) < 1}
        = ⋂ u ∈ Finset.range (l + 1), {d | d (t - 1 - u) < 1} := by
      ext d; simp [Nat.lt_succ_iff]
    refine Measurable.ite ?_ (measurable_const.sub (measurable_pi_apply _)) measurable_const
    rw [e]
    exact Finset.measurableSet_biInter _
      (fun u _ => measurableSet_lt (measurable_pi_apply _) measurable_const)
  · simp only [if_neg hl]; exact measurable_const

lemma slb_y_meas_path (k : ℕ) (v : ℝ) (t : ℕ) :
    Measurable (fun d : ℕ → ℝ => slb_y k v d t) := by
  unfold slb_y
  exact measurable_const.max (measurable_const.min (measurable_const.add
    (Finset.measurable_sum _ (fun l _ => slb_a_meas v t l))))

lemma slb_Z_meas_path (m i : ℕ) : Measurable (fun d : ℕ → ℝ => slb_Z m d i) :=
  Finset.measurable_sum _ (fun j _ => measurable_pi_apply _)

lemma slb_Phi_meas_path (m k : ℕ) (v : ℝ) (c : ℕ) :
    Measurable (fun d : ℕ → ℝ => slb_Phi m k v d c) := by
  unfold slb_Phi
  exact (Measurable.ite (slb_LS_meas m c) (measurable_const.max
    ((slb_y_meas_path k v c).sub (slb_Z_meas_path m c))) measurable_const).add
    (Measurable.ite (slb_AL_meas _ _) measurable_const measurable_const)

lemma slb_phi_meas_path (m K : ℕ) (s : ℝ) (c : ℕ) :
    Measurable (fun d : ℕ → ℝ => slb_phi m K s d c) := by
  unfold slb_phi
  refine Measurable.ite (slb_LS_meas m c) ?_ measurable_const
  exact (measurable_const.sub (slb_Z_meas_path m c)).add (Finset.measurable_sum _
    (fun ℓ _ => Measurable.ite (slb_Mod_meas c ℓ)
      ((slb_Z_meas_path m c).sub (slb_Z_meas_path m (c - ℓ))) measurable_const))

lemma slb_path_meas {μ : Measure ℝ} (S : DemandEnv μ) :
    Measurable (fun ω => fun j => S.D j ω) :=
  measurable_pi_lambda _ (fun j => slb_D_meas S j)

lemma slb_y_congr (k : ℕ) (v : ℝ) (d d' : ℕ → ℝ) (t : ℕ) (h : ∀ j < t, d j = d' j) :
    slb_y k v d t = slb_y k v d' t := by
  unfold slb_y
  congr 3
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold slb_a
  by_cases hl : l + 1 ≤ t
  · rw [if_pos hl, if_pos hl]
    have hiff : (∀ u ≤ l, d (t - 1 - u) < 1) ↔ (∀ u ≤ l, d' (t - 1 - u) < 1) :=
      forall_congr' (fun u => imp_congr_right (fun hu => by rw [h _ (by omega)]))
    by_cases hc : ∀ u ≤ l, d (t - 1 - u) < 1
    · rw [if_pos hc, if_pos (hiff.1 hc), h _ (by omega)]
    · rw [if_neg hc, if_neg (fun h' => hc (hiff.2 h'))]
  · rw [if_neg hl, if_neg hl]

lemma slb_y_adapted {μ : Measure ℝ} (S : DemandEnv μ) (k : ℕ) (v : ℝ) (t : ℕ) :
    Measurable[S.𝓕 t] (fun ω => slb_y k v (fun j => S.D j ω) t) := by
  have htr : Measurable[S.𝓕 t] (fun ω => fun j => if j < t then S.D j ω else 0) := by
    refine @measurable_pi_lambda _ _ _ (S.𝓕 t) _ _ (fun j => ?_)
    by_cases hj : j < t
    · simp only [if_pos hj]; exact slb_D_meas_le S j t hj
    · simp only [if_neg hj]; exact measurable_const
  have e : (fun ω => slb_y k v (fun j => S.D j ω) t)
      = (fun d => slb_y k v d t) ∘ (fun ω => fun j => if j < t then S.D j ω else 0) := by
    funext ω
    exact slb_y_congr k v _ _ t (fun j hj => by simp [hj])
  rw [e]
  exact (slb_y_meas_path k v t).comp htr

/-- The adaptive policy. -/
noncomputable def slb_pol {μ : Measure ℝ} (S : DemandEnv μ) (k : ℕ) (v : ℝ) : Policy S :=
  ⟨fun t ω => slb_y k v (fun j => S.D j ω) t, fun t => slb_y_adapted S k v t⟩

/-! ## Patterns of single-date functions and their integrals -/

noncomputable def slb_Lw (x : ℝ) : ℝ := if x < 1 then 1 else 0
noncomputable def slb_Hi (x : ℝ) : ℝ := if x < 1 then 0 else 1
noncomputable def slb_Zr (x : ℝ) : ℝ := if x = 0 then 1 else 0
noncomputable def slb_cl (x : ℝ) : ℝ := max 0 (min 1 x)

lemma slb_Lw_meas : Measurable slb_Lw :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const
lemma slb_Hi_meas : Measurable slb_Hi :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const
lemma slb_Zr_meas : Measurable slb_Zr :=
  Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
lemma slb_cl_meas : Measurable slb_cl := measurable_const.max (measurable_const.min measurable_id)

/-- Pattern of a last window start: low on `m` dates, then high. -/
noncomputable def slb_pLS (m u : ℕ) (x : ℝ) : ℝ := if u < m then slb_Lw x else slb_Hi x
/-- The same pattern, weighted by the demand of date `i`. -/
noncomputable def slb_pD (m i u : ℕ) (x : ℝ) : ℝ :=
  slb_pLS m u x * (if u = i then slb_cl x else 1)
/-- The same pattern, weighted by `exp (θ Z)`. -/
noncomputable def slb_pE (m : ℕ) (θ : ℝ) (u : ℕ) (x : ℝ) : ℝ :=
  if u < m then slb_Lw x * Real.exp (θ * slb_cl x) else slb_Hi x
/-- Pattern of a high date followed by zeros. -/
noncomputable def slb_pM (u : ℕ) (x : ℝ) : ℝ := if u = 0 then slb_Hi x else slb_Zr x

lemma slb_pLS_meas (m u : ℕ) : Measurable (slb_pLS m u) := by
  unfold slb_pLS; split_ifs
  · exact slb_Lw_meas
  · exact slb_Hi_meas
lemma slb_pD_meas (m i u : ℕ) : Measurable (slb_pD m i u) := by
  unfold slb_pD; split_ifs
  · exact (slb_pLS_meas m u).mul slb_cl_meas
  · exact (slb_pLS_meas m u).mul measurable_const
lemma slb_pE_meas (m : ℕ) (θ : ℝ) (u : ℕ) : Measurable (slb_pE m θ u) := by
  unfold slb_pE; split_ifs
  · exact slb_Lw_meas.mul (Real.measurable_exp.comp (measurable_const.mul slb_cl_meas))
  · exact slb_Hi_meas
lemma slb_pM_meas (u : ℕ) : Measurable (slb_pM u) := by
  unfold slb_pM; split_ifs
  · exact slb_Hi_meas
  · exact slb_Zr_meas

lemma slb_Lw_abs (x : ℝ) : |slb_Lw x| ≤ 1 := by unfold slb_Lw; split_ifs <;> norm_num
lemma slb_Hi_abs (x : ℝ) : |slb_Hi x| ≤ 1 := by unfold slb_Hi; split_ifs <;> norm_num
lemma slb_pLS_abs (m u : ℕ) (x : ℝ) : |slb_pLS m u x| ≤ 1 := by
  unfold slb_pLS; split_ifs
  · exact slb_Lw_abs x
  · exact slb_Hi_abs x
lemma slb_pD_abs (m i u : ℕ) (x : ℝ) : |slb_pD m i u x| ≤ 1 := by
  unfold slb_pD
  rw [abs_mul]
  have h1 := slb_pLS_abs m u x
  have h2 : |(if u = i then slb_cl x else 1)| ≤ 1 := by
    split_ifs
    · unfold slb_cl
      rw [abs_le]; constructor
      · linarith [le_max_left 0 (min 1 x)]
      · exact max_le (by norm_num) (min_le_left _ _)
    · norm_num
  calc |slb_pLS m u x| * |(if u = i then slb_cl x else 1)| ≤ 1 * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 1 := by norm_num
lemma slb_pE_abs (m : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (u : ℕ) (x : ℝ) :
    |slb_pE m θ u x| ≤ Real.exp θ := by
  have he : 1 ≤ Real.exp θ := Real.one_le_exp hθ
  unfold slb_pE; split_ifs
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := slb_Lw_abs x
    have h2 : Real.exp (θ * slb_cl x) ≤ Real.exp θ := by
      apply Real.exp_le_exp.2
      have : slb_cl x ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      nlinarith
    calc |slb_Lw x| * Real.exp (θ * slb_cl x) ≤ 1 * Real.exp θ :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ = Real.exp θ := one_mul _
  · exact (slb_Hi_abs x).trans he

lemma slb_prod_abs_le (f : ℕ → ℝ → ℝ) (B : ℝ) (hf : ∀ u x, |f u x| ≤ B) (L : ℕ)
    (x : ℕ → ℝ) : |∏ u ∈ Finset.range L, f u (x u)| ≤ B ^ L := by
  rw [Finset.abs_prod]
  calc ∏ u ∈ Finset.range L, |f u (x u)| ≤ ∏ u ∈ Finset.range L, B :=
        Finset.prod_le_prod (fun u _ => abs_nonneg _) (fun u _ => hf u (x u))
    _ = B ^ L := by rw [Finset.prod_const, Finset.card_range]

lemma slb_int_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hC ω))

section ThreePoint

variable (a b c v : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hv0 : 0 < v) (hv1 : v < 1)
include ha hb hc hv0 hv1

lemma slb_int_pLS (m u : ℕ) :
    ∫ x, slb_pLS m u x ∂(slb_mu a b c v) = if u < m then b + c else a := by
  rw [slb_mu_integral a b c v ha.le hb.le hc.le]
  unfold slb_pLS slb_Lw slb_Hi
  split_ifs <;> simp_all <;> linarith

lemma slb_int_pD (m i u : ℕ) (hi : i < m) :
    ∫ x, slb_pD m i u x ∂(slb_mu a b c v) = if u = i then b * v else (if u < m then b + c else a) := by
  rw [slb_mu_integral a b c v ha.le hb.le hc.le]
  have hcl1 : slb_cl 1 = 1 := by unfold slb_cl; norm_num
  have hclv : slb_cl v = v := by unfold slb_cl; rw [min_eq_right hv1.le, max_eq_right hv0.le]
  have hcl0 : slb_cl 0 = 0 := by unfold slb_cl; norm_num
  unfold slb_pD slb_pLS slb_Lw slb_Hi
  by_cases hui : u = i
  · subst hui
    simp [hi, hcl1, hclv, hcl0, hv1]
  · by_cases hum : u < m
    · simp [hui, hum, hv1]
    · simp [hui, hum, hv1]

lemma slb_int_pE (m : ℕ) (θ : ℝ) (u : ℕ) :
    ∫ x, slb_pE m θ u x ∂(slb_mu a b c v)
      = if u < m then b * Real.exp (θ * v) + c else a := by
  rw [slb_mu_integral a b c v ha.le hb.le hc.le]
  have hclv : slb_cl v = v := by unfold slb_cl; rw [min_eq_right hv1.le, max_eq_right hv0.le]
  have hcl0 : slb_cl 0 = 0 := by unfold slb_cl; norm_num
  unfold slb_pE slb_Lw slb_Hi
  split_ifs <;> simp_all

lemma slb_int_Lw : ∫ x, slb_Lw x ∂(slb_mu a b c v) = b + c := by
  rw [slb_mu_integral a b c v ha.le hb.le hc.le]
  unfold slb_Lw
  simp [hv1]

lemma slb_int_pM (u : ℕ) : ∫ x, slb_pM u x ∂(slb_mu a b c v) = if u = 0 then a else c := by
  rw [slb_mu_integral a b c v ha.le hb.le hc.le]
  unfold slb_pM slb_Hi slb_Zr
  split_ifs <;> simp_all [hv0.ne']

end ThreePoint

lemma slb_prod_mark (A B : ℝ) (m i : ℕ) (hi : i < m) :
    ∏ u ∈ Finset.range m, (if u = i then A else B) = A * B ^ (m - 1) := by
  rw [← Finset.mul_prod_erase (Finset.range m) _ (Finset.mem_range.2 hi), if_pos rfl]
  congr 1
  rw [Finset.prod_congr rfl (fun u hu => if_neg (Finset.ne_of_mem_erase hu)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range]

lemma slb_prod_LS (A B : ℝ) (m : ℕ) :
    ∏ u ∈ Finset.range (m + 1), (if u < m then A else B) = A ^ m * B := by
  rw [Finset.prod_range_succ, if_neg (lt_irrefl m),
    Finset.prod_congr rfl (fun u hu => if_pos (Finset.mem_range.1 hu)), Finset.prod_const,
    Finset.card_range]

/-! ## Pathwise identities for the patterns -/

lemma slb_AL_prod (d : ℕ → ℝ) (j L : ℕ) :
    (if slb_AL d j L then (1 : ℝ) else 0) = ∏ u ∈ Finset.range L, slb_Lw (d (j + u)) := by
  unfold slb_Lw
  rw [Finset.prod_boole]
  congr 1
  simp [slb_AL]

lemma slb_LS_prod (m : ℕ) (d : ℕ → ℝ) (c : ℕ) :
    (if slb_LS m d c then (1 : ℝ) else 0)
      = ∏ u ∈ Finset.range (m + 1), slb_pLS m u (d (c + u)) := by
  rw [Finset.prod_range_succ]
  have h1 : ∏ u ∈ Finset.range m, slb_pLS m u (d (c + u)) = if slb_AL d c m then 1 else 0 := by
    rw [Finset.prod_congr rfl (fun u hu => by rw [slb_pLS, if_pos (Finset.mem_range.1 hu)]),
      slb_AL_prod]
  rw [h1]
  have hm' : slb_pLS m m (d (c + m)) = slb_Hi (d (c + m)) := by simp [slb_pLS]
  rw [hm']
  unfold slb_Hi slb_LS
  by_cases h2 : slb_AL d c m <;> by_cases h3 : d (c + m) < 1 <;> simp [h2, h3]

lemma slb_LSD_prod (m : ℕ) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t ∧ d t ≤ 1) (c i : ℕ) (hi : i < m) :
    (if slb_LS m d c then d (c + i) else 0)
      = ∏ u ∈ Finset.range (m + 1), slb_pD m i u (d (c + u)) := by
  unfold slb_pD
  rw [Finset.prod_mul_distrib, ← slb_LS_prod, Finset.prod_ite_eq',
    if_pos (Finset.mem_range.2 (by omega))]
  have : slb_cl (d (c + i)) = d (c + i) := by
    unfold slb_cl; rw [min_eq_right (hd _).2, max_eq_right (hd _).1]
  rw [this]
  split_ifs <;> simp

lemma slb_LSE_prod (m : ℕ) (θ : ℝ) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t ∧ d t ≤ 1) (c : ℕ) :
    (if slb_LS m d c then Real.exp (θ * slb_Z m d c) else 0)
      = ∏ u ∈ Finset.range (m + 1), slb_pE m θ u (d (c + u)) := by
  have h1 : ∀ u, slb_pE m θ u (d (c + u))
      = slb_pLS m u (d (c + u)) * (if u < m then Real.exp (θ * d (c + u)) else 1) := by
    intro u
    have : slb_cl (d (c + u)) = d (c + u) := by
      unfold slb_cl; rw [min_eq_right (hd _).2, max_eq_right (hd _).1]
    unfold slb_pE slb_pLS
    split_ifs <;> simp [this]
  rw [Finset.prod_congr rfl (fun u _ => h1 u), Finset.prod_mul_distrib, ← slb_LS_prod,
    Finset.prod_range_succ (fun u => if u < m then Real.exp (θ * d (c + u)) else 1),
    if_neg (lt_irrefl m), mul_one,
    Finset.prod_congr rfl (fun u hu => if_pos (Finset.mem_range.1 hu)), ← Real.exp_sum,
    ← Finset.mul_sum]
  unfold slb_Z
  split_ifs <;> simp

lemma slb_Mod_prod (d : ℕ → ℝ) (c ℓ : ℕ) (hc : ℓ + 1 ≤ c) :
    (if slb_Mod d c ℓ then (1 : ℝ) else 0)
      = ∏ u ∈ Finset.range (ℓ + 1), slb_pM u (d (c - ℓ - 1 + u)) := by
  rw [Finset.prod_range_succ']
  have h1 : ∏ u ∈ Finset.range ℓ, slb_pM (u + 1) (d (c - ℓ - 1 + (u + 1)))
      = if ∀ u < ℓ, d (c - ℓ + u) = 0 then 1 else 0 := by
    rw [Finset.prod_congr rfl (fun u hu => by
      rw [slb_pM, if_neg (by omega), show c - ℓ - 1 + (u + 1) = c - ℓ + u by omega])]
    unfold slb_Zr
    rw [Finset.prod_boole]
    simp
  rw [h1]
  simp only [slb_pM, if_true, add_zero, slb_Hi, slb_Mod, hc, true_and]
  split_ifs <;> simp_all

/-! ## Almost sure support and the product formula with a trivial factor -/

lemma slb_good (a b c v : ℝ) (S : DemandEnv (slb_mu a b c v)) :
    ∀ᵐ ω ∂S.P, ∀ t, S.D t ω = 0 ∨ S.D t ω = v ∨ S.D t ω = 1 := by
  rw [ae_all_iff]
  intro t
  have hs : MeasurableSet ({0, v, 1} : Set ℝ)ᶜ :=
    (((measurableSet_singleton (1 : ℝ)).insert v).insert 0).compl
  have h0 : slb_mu a b c v ({0, v, 1} : Set ℝ)ᶜ = 0 := by
    unfold slb_mu
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    simp
  have h1 : S.P (S.D t ⁻¹' ({0, v, 1} : Set ℝ)ᶜ) = 0 := by
    rw [← Measure.map_apply (slb_D_meas S t) hs, S.law t, h0]
  rw [ae_iff]
  have e : {ω | ¬ (S.D t ω = 0 ∨ S.D t ω = v ∨ S.D t ω = 1)}
      = S.D t ⁻¹' ({0, v, 1} : Set ℝ)ᶜ := by
    ext ω; simp
  rw [e]; exact h1

lemma slb_good_bounds (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1) (x : ℝ) (hx : x = 0 ∨ x = v ∨ x = 1) :
    0 ≤ x ∧ x ≤ 1 ∧ (x < 1 → x ≤ v) := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨le_rfl, by norm_num, fun _ => hv0.le⟩
  · exact ⟨hv0.le, hv1.le, fun _ => le_rfl⟩
  · exact ⟨by norm_num, le_rfl, fun h => absurd h (lt_irrefl 1)⟩

lemma slb_block1 {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (a : ℕ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ u, Measurable (f u)) (L : ℕ) :
    ∫ ω, ∏ u ∈ Finset.range L, f u (S.D (a + u) ω) ∂S.P
      = ∏ u ∈ Finset.range L, ∫ x, f u x ∂μ := by
  have := slb_block S a (fun _ => (1 : ℝ)) measurable_const f hf L
  simpa using this

lemma slb_prod_meas {μ : Measure ℝ} (S : DemandEnv μ) (a : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ u, Measurable (f u)) (L : ℕ) :
    Measurable (fun ω => ∏ u ∈ Finset.range L, f u (S.D (a + u) ω)) :=
  Finset.measurable_prod _ (fun u _ => (hf u).comp (slb_D_meas S _))

lemma slb_exp_bound (θ x : ℝ) (hθ : 0 < θ) : max 0 x ≤ Real.exp (θ * x) / θ := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left h]; positivity
  · rw [max_eq_right h, le_div_iff₀ hθ]
    have := Real.add_one_le_exp (θ * x)
    nlinarith

/-! ## The charge integral for the adaptive policy -/

lemma slb_Phi_int (a b c v : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hv0 : 0 < v) (hv1 : v < 1) (m k : ℕ) (hkv : (k : ℝ) * v ≤ 1) (θ : ℝ) (hθ : 0 < θ)
    (S : DemandEnv (slb_mu a b c v)) (cc : ℕ) :
    ∫ ω, slb_Phi m k v (fun j => S.D j ω) cc ∂S.P ≤
      (∫ ω, slb_y k v (fun j => S.D j ω) cc ∂S.P) * ((b + c) ^ m * a)
      - m * (b * v * (b + c) ^ (m - 1) * a)
      + Real.exp (-(θ * (1 - k * v))) / θ * ((b * Real.exp (θ * v) + c) ^ m * a)
      + (b + c) ^ (m + k + 1) := by
  haveI := slb_mu_prob a b c v ha.le hb.le hc.le habc
  have hkv0 : 0 ≤ (k : ℝ) * v := mul_nonneg (Nat.cast_nonneg k) hv0.le
  set K0 := Real.exp (-(θ * (1 - k * v))) / θ with hK0
  set Y : S.Ω → ℝ := fun ω => slb_y k v (fun j => S.D j ω) cc with hY
  set P1 : S.Ω → ℝ := fun ω => ∏ u ∈ Finset.range (m + 1), slb_pLS m u (S.D (cc + u) ω)
    with hP1
  set P2 : ℕ → S.Ω → ℝ := fun i ω => ∏ u ∈ Finset.range (m + 1), slb_pD m i u (S.D (cc + u) ω)
    with hP2
  set P3 : S.Ω → ℝ := fun ω => ∏ u ∈ Finset.range (m + 1), slb_pE m θ u (S.D (cc + u) ω)
    with hP3
  set P4 : S.Ω → ℝ := fun ω => ∏ u ∈ Finset.range (m + k + 1),
    slb_Lw (S.D (cc - (k + 1) + u) ω) with hP4
  have hYm : Measurable Y := (slb_y_adapted S k v cc).mono (S.𝓕.le cc) le_rfl
  have hYb : ∀ ω, |Y ω| ≤ 1 := by
    intro ω
    have h1 := slb_y_le k v hkv0 (fun j => S.D j ω) cc
    have h2 := slb_y_ge k v (fun j => S.D j ω) cc
    rw [abs_le]; constructor <;> linarith
  -- integrability
  have iP1 : Integrable (fun ω => Y ω * P1 ω) S.P := by
    refine slb_int_bdd _ _ (hYm.mul (slb_prod_meas S cc _ (slb_pLS_meas m) _)) 1 (fun ω => ?_)
    rw [abs_mul]
    have h2 := slb_prod_abs_le (slb_pLS m) 1 (slb_pLS_abs m) (m + 1) (fun u => S.D (cc + u) ω)
    rw [one_pow] at h2
    calc |Y ω| * |P1 ω| ≤ 1 * 1 := mul_le_mul (hYb ω) h2 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have iP2 : ∀ i, Integrable (P2 i) S.P := by
    intro i
    refine slb_int_bdd _ _ (slb_prod_meas S cc _ (slb_pD_meas m i) _) 1 (fun ω => ?_)
    have h2 := slb_prod_abs_le (slb_pD m i) 1 (slb_pD_abs m i) (m + 1) (fun u => S.D (cc + u) ω)
    rwa [one_pow] at h2
  have iP3 : Integrable P3 S.P :=
    slb_int_bdd _ _ (slb_prod_meas S cc _ (slb_pE_meas m θ) _) _ (fun ω =>
      slb_prod_abs_le (slb_pE m θ) _ (slb_pE_abs m θ hθ.le) (m + 1) (fun u => S.D (cc + u) ω))
  have iP4 : Integrable P4 S.P := by
    refine slb_int_bdd _ _ (slb_prod_meas S (cc - (k + 1)) _ (fun _ => slb_Lw_meas) _) 1
      (fun ω => ?_)
    have h2 := slb_prod_abs_le (fun _ => slb_Lw) 1 (fun _ => slb_Lw_abs) (m + k + 1)
      (fun u => S.D (cc - (k + 1) + u) ω)
    rwa [one_pow] at h2
  -- the pathwise bound
  have hpath : ∀ᵐ ω ∂S.P, slb_Phi m k v (fun j => S.D j ω) cc
      ≤ Y ω * P1 ω - ∑ i ∈ Finset.range m, P2 i ω + K0 * P3 ω + P4 ω := by
    filter_upwards [slb_good a b c v S] with ω hω
    set d : ℕ → ℝ := fun j => S.D j ω with hd
    have hb' : ∀ t, 0 ≤ d t ∧ d t ≤ 1 := fun t =>
      ⟨(slb_good_bounds v hv0 hv1 _ (hω t)).1, (slb_good_bounds v hv0 hv1 _ (hω t)).2.1⟩
    have e1 : P1 ω = if slb_LS m d cc then 1 else 0 := (slb_LS_prod m d cc).symm
    have e2 : ∀ i ∈ Finset.range m, P2 i ω = if slb_LS m d cc then d (cc + i) else 0 :=
      fun i hi => (slb_LSD_prod m d hb' cc i (Finset.mem_range.1 hi)).symm
    have e3 : P3 ω = if slb_LS m d cc then Real.exp (θ * slb_Z m d cc) else 0 :=
      (slb_LSE_prod m θ d hb' cc).symm
    have e4 : P4 ω = if slb_AL d (cc - (k + 1)) (m + k + 1) then 1 else 0 :=
      (slb_AL_prod d _ _).symm
    rw [e1, Finset.sum_congr rfl e2, e3, e4]
    unfold slb_Phi
    by_cases hLS : slb_LS m d cc
    · simp only [if_pos hLS, mul_one]
      have hZ : ∑ i ∈ Finset.range m, d (cc + i) = slb_Z m d cc := rfl
      have hYd : Y ω = slb_y k v d cc := rfl
      rw [hZ, hYd]
      set yv := slb_y k v d cc
      set Zv := slb_Z m d cc
      have hy1 : 1 - k * v ≤ yv := slb_y_ge k v d cc
      have hsplit : max 0 (yv - Zv) = (yv - Zv) + max 0 (Zv - yv) := by
        rcases le_total yv Zv with h | h
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      have h2 : max 0 (Zv - yv) ≤ max 0 (Zv - (1 - k * v)) := max_le_max le_rfl (by linarith)
      have h3 := slb_exp_bound θ (Zv - (1 - k * v)) hθ
      have h4 : Real.exp (θ * (Zv - (1 - k * v))) / θ = K0 * Real.exp (θ * Zv) := by
        rw [hK0, div_mul_eq_mul_div, ← Real.exp_add]
        congr 2; ring
      linarith
    · simp only [if_neg hLS, mul_zero, Finset.sum_const_zero, sub_zero, zero_add]
      linarith
  have iS : Integrable (fun ω => ∑ i ∈ Finset.range m, P2 i ω) S.P :=
    integrable_finset_sum _ (fun i _ => iP2 i)
  have hRint : Integrable
      (fun ω => Y ω * P1 ω - ∑ i ∈ Finset.range m, P2 i ω + K0 * P3 ω + P4 ω) S.P :=
    ((iP1.sub iS).add (iP3.const_mul K0)).add iP4
  have hmono := integral_mono_of_nonneg
    (Eventually.of_forall (fun ω => slb_Phi_nonneg m k v (fun j => S.D j ω) cc)) hRint hpath
  refine hmono.trans (le_of_eq ?_)
  have hI1 : ∫ ω, Y ω * P1 ω ∂S.P = (∫ ω, Y ω ∂S.P) * ((b + c) ^ m * a) := by
    rw [slb_block S cc Y (slb_y_adapted S k v cc) (slb_pLS m) (slb_pLS_meas m) (m + 1),
      Finset.prod_congr rfl (fun u _ => slb_int_pLS a b c v ha hb hc hv0 hv1 m u), slb_prod_LS]
  have hI2 : ∀ i ∈ Finset.range m, ∫ ω, P2 i ω ∂S.P = b * v * (b + c) ^ (m - 1) * a := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [slb_block1 S cc (slb_pD m i) (slb_pD_meas m i) (m + 1),
      Finset.prod_congr rfl (fun u _ => slb_int_pD a b c v ha hb hc hv0 hv1 m i u hi'),
      Finset.prod_range_succ, if_neg (by omega), if_neg (lt_irrefl m)]
    have e : ∀ u ∈ Finset.range m, (if u = i then b * v else if u < m then b + c else a)
        = (if u = i then b * v else b + c) := by
      intro u hu
      have := Finset.mem_range.1 hu
      by_cases hui : u = i <;> simp [hui, this]
    rw [Finset.prod_congr rfl e, slb_prod_mark _ _ m i hi']
  have hI3 : ∫ ω, P3 ω ∂S.P = (b * Real.exp (θ * v) + c) ^ m * a := by
    rw [slb_block1 S cc (slb_pE m θ) (slb_pE_meas m θ) (m + 1),
      Finset.prod_congr rfl (fun u _ => slb_int_pE a b c v ha hb hc hv0 hv1 m θ u), slb_prod_LS]
  have hI4 : ∫ ω, P4 ω ∂S.P = (b + c) ^ (m + k + 1) := by
    rw [slb_block1 S (cc - (k + 1)) (fun _ => slb_Lw) (fun _ => slb_Lw_meas) (m + k + 1),
      Finset.prod_congr rfl (fun u _ => slb_int_Lw a b c v ha hb hc hv0 hv1), Finset.prod_const,
      Finset.card_range]
  have i12 : Integrable (fun ω => Y ω * P1 ω - ∑ i ∈ Finset.range m, P2 i ω) S.P := iP1.sub iS
  have i3 : Integrable (fun ω => K0 * P3 ω) S.P := iP3.const_mul K0
  have i123 : Integrable (fun ω => Y ω * P1 ω - ∑ i ∈ Finset.range m, P2 i ω + K0 * P3 ω) S.P :=
    i12.add i3
  rw [integral_add i123 iP4, integral_add i12 i3, integral_sub iP1 iS,
    integral_finset_sum _ (fun i _ => iP2 i), integral_const_mul, hI1, hI3, hI4,
    Finset.sum_congr rfl hI2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## The newsvendor cost for the three-point law -/

lemma slb_max_split (x : ℝ) : max 0 x = x + max 0 (-x) := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma slb_mis_formula (a b c v h p w : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (m : ℕ)
    (hslope : h * (b + c) - p * a = -(w * a * (b + c) ^ m)) (y : ℝ) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    mismatch (slb_mu a b c v) h p y
      = h * (b + c - b * v) + w * a * (b + c) ^ m * (1 - y) + b * (h + p) * max 0 (v - y) := by
  unfold mismatch
  rw [slb_mu_integral a b c v ha.le hb.le hc.le]
  have e1 : max 0 (y - 1) = 0 := max_eq_left (by linarith)
  have e2 : max 0 (1 - y) = 1 - y := max_eq_right (by linarith)
  have e3 : max 0 (y - 0) = y := by rw [sub_zero, max_eq_right hy0]
  have e4 : max 0 (0 - y) = 0 := max_eq_left (by linarith)
  have e5 : max 0 (y - v) = (y - v) + max 0 (v - y) := by
    rw [slb_max_split (y - v), neg_sub]
  rw [e1, e2, e3, e4, e5]
  linear_combination (y - 1) * hslope

lemma slb_mis_pos (a b c v h p : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h)
    (hp : 0 < p) (y : ℝ) : 0 < mismatch (slb_mu a b c v) h p y := by
  unfold mismatch
  rw [slb_mu_integral a b c v ha.le hb.le hc.le]
  have t1 : 0 ≤ h * max 0 (y - 1) + p * max 0 (1 - y) := by positivity
  have t2 : 0 ≤ h * max 0 (y - v) + p * max 0 (v - y) := by positivity
  have t3 : 0 ≤ h * max 0 (y - 0) + p * max 0 (0 - y) := by positivity
  rcases lt_or_ge y 1 with hy | hy
  · have : 0 < p * max 0 (1 - y) := mul_pos hp (lt_max_of_lt_right (by linarith))
    have : 0 < a * (h * max 0 (y - 1) + p * max 0 (1 - y)) :=
      mul_pos ha (by linarith [mul_nonneg hh.le (le_max_left 0 (y - 1))])
    nlinarith [mul_nonneg hb.le t2, mul_nonneg hc.le t3]
  · have : 0 < h * max 0 (y - 0) := mul_pos hh (lt_max_of_lt_right (by linarith))
    have : 0 < c * (h * max 0 (y - 0) + p * max 0 (0 - y)) :=
      mul_pos hc (by linarith [mul_nonneg hp.le (le_max_left 0 (0 - y))])
    nlinarith [mul_nonneg ha.le t1, mul_nonneg hb.le t2]

lemma slb_freeze {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {V : Ω → β} (hX : Measurable X) (hV : Measurable V)
    (hind : IndepFun X V P) (F : ℝ × β → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind
  calc ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ z, F z ∂(P.map (fun ω => (X ω, V ω))) :=
        (lintegral_map hF (hX.prodMk hV)).symm
    _ = ∫⁻ z, F z ∂((P.map X).prod (P.map V)) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ v, F (x, v) ∂(P.map V) ∂(P.map X) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := lintegral_map hF.lintegral_prod_right' hX

lemma slb_freeze_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (h p : ℝ) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hint : ∀ y, Integrable (fun x => h * max 0 (y - x) + p * max 0 (x - y)) μ)
    (T : DemandEnv μ) (i : ℕ) (Y : T.Ω → ℝ) (hY : Measurable[T.𝓕 i] Y) :
    ∫⁻ ω, ENNReal.ofReal (h * max 0 (Y ω - T.D i ω) + p * max 0 (T.D i ω - Y ω)) ∂T.P
      = ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (Y ω)) ∂T.P := by
  have hYm : Measurable Y := hY.mono (T.𝓕.le i) le_rfl
  have hind : IndepFun Y (T.D i) T.P := by
    have h1 : Indep (MeasurableSpace.comap (T.D i) inferInstance)
        (MeasurableSpace.comap Y inferInstance) T.P :=
      indep_of_indep_of_le_right (T.indep i) hY.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hF : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (h * max 0 (z.1 - z.2) + p * max 0 (z.2 - z.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (measurable_fst.sub measurable_snd))).add (measurable_const.mul (measurable_const.max
      (measurable_snd.sub measurable_fst))))
  have hfr := slb_freeze hYm (slb_D_meas T i) hind _ hF
  rw [T.law i] at hfr
  have hinner : ∀ y : ℝ, ∫⁻ v, ENNReal.ofReal (h * max 0 (y - v) + p * max 0 (v - y)) ∂μ
      = ENNReal.ofReal (mismatch μ h p y) := by
    intro y
    unfold mismatch
    rw [ofReal_integral_eq_lintegral_ofReal (hint y)
      (Eventually.of_forall (fun v => add_nonneg (mul_nonneg hh (le_max_left _ _))
        (mul_nonneg hp (le_max_left _ _))))]
  simp only at hfr
  rw [hfr]
  simp_rw [hinner]

/-! ## Upper bound on the optimum: the adaptive policy -/

theorem slb_opt_upper (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w)
    (a b c v : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hv0 : 0 < v) (hv1 : v < 1) (m k : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k + 2 ≤ m)
    (hkv : ((k : ℝ) + 1) * v ≤ 1) (θ : ℝ) (hθ : 0 < θ)
    (hslope : h * (b + c) - p * a = -(w * a * (b + c) ^ m)) :
    optCost (slb_mu a b c v) m h p w ≤ ENNReal.ofReal
      (h * (b + c - b * v) + w * a * (b + c) ^ m - w * (m * (b * v * (b + c) ^ (m - 1) * a))
        + w * (Real.exp (-(θ * (1 - k * v))) / θ * ((b * Real.exp (θ * v) + c) ^ m * a)
          + (b + c) ^ (m + k + 1))) := by
  haveI := slb_mu_prob a b c v ha.le hb.le hc.le habc
  obtain ⟨S⟩ := demandEnv_nonempty (slb_mu a b c v)
  set μ := slb_mu a b c v with hμ
  set π := slb_pol S k v with hπ
  set B0 := h * (b + c - b * v) with hB0
  set s1 := w * a * (b + c) ^ m with hs1
  set Q := (m : ℝ) * (b * v * (b + c) ^ (m - 1) * a) with hQ
  set E := Real.exp (-(θ * (1 - k * v))) / θ * ((b * Real.exp (θ * v) + c) ^ m * a)
    + (b + c) ^ (m + k + 1) with hE
  set R := B0 + s1 - w * Q + w * E with hR
  have hkv0 : 0 ≤ (k : ℝ) * v := by positivity
  have hkv1 : (k : ℝ) * v ≤ 1 := by nlinarith
  have hyv : ∀ d t, v ≤ slb_y k v d t := fun d t =>
    le_trans (by nlinarith) (slb_y_ge k v d t)
  have hy1 : ∀ d t, slb_y k v d t ≤ 1 := fun d t => slb_y_le k v hkv0 d t
  have hB0nn : 0 ≤ B0 := mul_nonneg hh.le (by nlinarith)
  have hs1nn : 0 ≤ s1 := by positivity
  have hg_aff : ∀ y, v ≤ y → y ≤ 1 → mismatch μ h p y = B0 + s1 * (1 - y) := by
    intro y hy0 hy1'
    rw [slb_mis_formula a b c v h p w ha hb hc m hslope y (by linarith) hy1',
      max_eq_left (by linarith : v - y ≤ 0)]
    ring
  have hg_anti : ∀ y y', 0 ≤ y → y ≤ y' → y' ≤ 1 → mismatch μ h p y' ≤ mismatch μ h p y := by
    intro y y' h0 h1 h2
    rw [slb_mis_formula a b c v h p w ha hb hc m hslope y' (by linarith) h2,
      slb_mis_formula a b c v h p w ha hb hc m hslope y h0 (by linarith)]
    have h3 : max 0 (v - y') ≤ max 0 (v - y) := max_le_max le_rfl (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ b * (h + p))
    have h5 := mul_le_mul_of_nonneg_left (by linarith : 1 - y' ≤ 1 - y) hs1nn
    linarith
  have hint : ∀ y, Integrable (fun x => h * max 0 (y - x) + p * max 0 (x - y)) μ :=
    fun y => slb_mu_integrable a b c v _
  -- notation for the path quantities
  have hπy : ∀ j ω, π.y j ω = slb_y k v (fun i => S.D i ω) j := fun j ω => rfl
  have hYmeas : ∀ t, Measurable (fun ω => stockAfterOrder m (fun i => S.D i ω)
      (fun j => π.y j ω) t) := fun t => (slb_Y_meas S π m t).mono (S.𝓕.le t) le_rfl
  have hymeas : ∀ t, Measurable (fun ω => slb_y k v (fun i => S.D i ω) t) := fun t =>
    (slb_y_adapted S k v t).mono (S.𝓕.le t) le_rfl
  have hPhimeas : ∀ cc, Measurable (fun ω => slb_Phi m k v (fun i => S.D i ω) cc) := fun cc =>
    (slb_Phi_meas_path m k v cc).comp (slb_path_meas S)
  have iPhi : ∀ cc, Integrable (fun ω => slb_Phi m k v (fun i => S.D i ω) cc) S.P := by
    intro cc
    refine (integrable_const (2 : ℝ)).mono' (hPhimeas cc).aestronglyMeasurable ?_
    filter_upwards [slb_good a b c v S] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (slb_Phi_nonneg _ _ _ _ _)]
    have hd0 : ∀ t, 0 ≤ S.D t ω := fun t => (slb_good_bounds v hv0 hv1 _ (hω t)).1
    have hZ := slb_Z_nonneg m (fun i => S.D i ω) hd0 cc
    have hy := hy1 (fun i => S.D i ω) cc
    unfold slb_Phi
    have t1 : (if slb_LS m (fun i => S.D i ω) cc then
        max 0 (slb_y k v (fun i => S.D i ω) cc - slb_Z m (fun i => S.D i ω) cc) else 0) ≤ 1 := by
      split_ifs
      · exact max_le (by norm_num) (by linarith)
      · norm_num
    have t2 : (if slb_AL (fun i => S.D i ω) (cc - (k + 1)) (m + k + 1) then (1 : ℝ) else 0)
        ≤ 1 := by split_ifs <;> norm_num
    linarith
  have iy : ∀ t, Integrable (fun ω => slb_y k v (fun i => S.D i ω) t) S.P := by
    intro t
    refine slb_int_bdd _ _ (hymeas t) 1 (fun ω => ?_)
    have h1 := hy1 (fun i => S.D i ω) t
    have h2 := hyv (fun i => S.D i ω) t
    rw [abs_le]; constructor <;> linarith
  -- the main estimate for `n` periods
  have hmain : ∀ n : ℕ, ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal
      (periodCost m h p w (fun i => S.D i ω) (fun j => π.y j ω) t) ∂S.P
        ≤ ENNReal.ofReal (n * R) := by
    intro n
    set mis : ℕ → S.Ω → ℝ := fun t ω =>
      h * max 0 (stockAfterOrder m (fun i => S.D i ω) (fun j => π.y j ω) t - S.D t ω)
        + p * max 0 (S.D t ω - stockAfterOrder m (fun i => S.D i ω) (fun j => π.y j ω) t)
      with hmis
    set U : S.Ω → ℝ := fun ω => ∑ cc ∈ Finset.range n, slb_Phi m k v (fun i => S.D i ω) cc
      with hU
    have hpath : ∀ᵐ ω ∂S.P, ∑ t ∈ Finset.range n, ENNReal.ofReal
        (periodCost m h p w (fun i => S.D i ω) (fun j => π.y j ω) t)
          ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (mis t ω) + ENNReal.ofReal (w * U ω) := by
      filter_upwards [slb_good a b c v S] with ω hω
      have hd0 : ∀ t, 0 ≤ S.D t ω := fun t => (slb_good_bounds v hv0 hv1 _ (hω t)).1
      have hdv : ∀ t, S.D t ω < 1 → S.D t ω ≤ v := fun t =>
        (slb_good_bounds v hv0 hv1 _ (hω t)).2.2
      have hyy0 : ∀ t, 0 ≤ π.y t ω := fun t => le_trans hv0.le (hyv _ t)
      have hsplit : ∀ t, periodCost m h p w (fun i => S.D i ω) (fun j => π.y j ω) t
          = mis t ω + w * expiry m (fun i => S.D i ω) (fun j => π.y j ω) t := fun t => rfl
      have hexp : ∑ t ∈ Finset.range n, expiry m (fun i => S.D i ω) (fun j => π.y j ω) t
          ≤ U ω := by
        rw [fifo_expiry_eq_packing m hm _ _ hd0 hyy0 n]
        exact slb_pack_upper m k v hm hk1 hkm hv0.le _ hd0 hdv n
      have hE0 : ∀ t, 0 ≤ expiry m (fun i => S.D i ω) (fun j => π.y j ω) t :=
        fun t => slb_expiry_nonneg _ _ _ _
      calc ∑ t ∈ Finset.range n, ENNReal.ofReal
            (periodCost m h p w (fun i => S.D i ω) (fun j => π.y j ω) t)
          ≤ ∑ t ∈ Finset.range n, (ENNReal.ofReal (mis t ω) + ENNReal.ofReal
              (w * expiry m (fun i => S.D i ω) (fun j => π.y j ω) t)) :=
            Finset.sum_le_sum (fun t _ => by rw [hsplit]; exact ENNReal.ofReal_add_le)
        _ = ∑ t ∈ Finset.range n, ENNReal.ofReal (mis t ω) + ∑ t ∈ Finset.range n,
              ENNReal.ofReal (w * expiry m (fun i => S.D i ω) (fun j => π.y j ω) t) :=
            Finset.sum_add_distrib
        _ ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (mis t ω) + ENNReal.ofReal (w * U ω) := by
            gcongr
            rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg hw.le (hE0 t)),
              ← Finset.mul_sum]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp hw.le)
    have hmis_meas : ∀ t, Measurable (fun ω => ENNReal.ofReal (mis t ω)) := fun t =>
      ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
        ((hYmeas t).sub (slb_D_meas S t)))).add (measurable_const.mul (measurable_const.max
        ((slb_D_meas S t).sub (hYmeas t)))))
    have hU_int : Integrable U S.P := integrable_finsetSum _ (fun cc _ => iPhi cc)
    have hU_nn : ∀ ω, 0 ≤ U ω := fun ω =>
      Finset.sum_nonneg (fun cc _ => slb_Phi_nonneg _ _ _ _ _)
    have hEy : ∀ t, ∫ ω, slb_y k v (fun i => S.D i ω) t ∂S.P ≤ 1 := by
      intro t
      calc ∫ ω, slb_y k v (fun i => S.D i ω) t ∂S.P ≤ ∫ ω, (1 : ℝ) ∂S.P :=
            integral_mono (iy t) (integrable_const 1) (fun ω => hy1 _ t)
        _ = 1 := by simp
    have hGnn : ∀ t, 0 ≤ B0 + s1 * (1 - ∫ ω, slb_y k v (fun i => S.D i ω) t ∂S.P) := by
      intro t
      have := mul_nonneg hs1nn (sub_nonneg.2 (hEy t))
      linarith
    have hPhinn : 0 ≤ w * ∑ cc ∈ Finset.range n,
        ∫ ω, slb_Phi m k v (fun i => S.D i ω) cc ∂S.P :=
      mul_nonneg hw.le (Finset.sum_nonneg (fun cc _ =>
        integral_nonneg (fun ω => slb_Phi_nonneg _ _ _ _ _)))
    calc ∫⁻ ω, ∑ t ∈ Finset.range n, ENNReal.ofReal
          (periodCost m h p w (fun i => S.D i ω) (fun j => π.y j ω) t) ∂S.P
        ≤ ∫⁻ ω, (∑ t ∈ Finset.range n, ENNReal.ofReal (mis t ω)
            + ENNReal.ofReal (w * U ω)) ∂S.P := lintegral_mono_ae hpath
      _ = ∑ t ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal (mis t ω) ∂S.P
            + ∫⁻ ω, ENNReal.ofReal (w * U ω) ∂S.P := by
          rw [lintegral_add_left (Finset.measurable_sum _ (fun t _ => hmis_meas t)),
            lintegral_finsetSum _ (fun t _ => hmis_meas t)]
      _ ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal
              (B0 + s1 * (1 - ∫ ω, slb_y k v (fun i => S.D i ω) t ∂S.P))
            + ENNReal.ofReal (w * ∑ cc ∈ Finset.range n,
              ∫ ω, slb_Phi m k v (fun i => S.D i ω) cc ∂S.P) := by
          gcongr with t ht
          · rw [slb_freeze_mis μ h p hh.le hp.le hint S t _ (slb_Y_meas S π m t)]
            have hst := fun ω => slb_stock_le m hm (fun i => S.D i ω) (fun j => π.y j ω)
              (fun j => hy1 _ j) t
            calc ∫⁻ ω, ENNReal.ofReal (mismatch μ h p
                  (stockAfterOrder m (fun i => S.D i ω) (fun j => π.y j ω) t)) ∂S.P
                ≤ ∫⁻ ω, ENNReal.ofReal (mismatch μ h p
                  (slb_y k v (fun i => S.D i ω) t)) ∂S.P :=
                  lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal
                    (hg_anti _ _ (le_trans hv0.le (hyv _ t)) (hst ω).1 (hst ω).2))
              _ = ∫⁻ ω, ENNReal.ofReal (B0 + s1 * (1 - slb_y k v (fun i => S.D i ω) t)) ∂S.P :=
                  lintegral_congr (fun ω => by rw [hg_aff _ (hyv _ t) (hy1 _ t)])
              _ = ENNReal.ofReal (∫ ω, B0 + s1 * (1 - slb_y k v (fun i => S.D i ω) t) ∂S.P) :=
                  (ofReal_integral_eq_lintegral_ofReal ((integrable_const B0).add
                    (((integrable_const 1).sub (iy t)).const_mul s1))
                    (Eventually.of_forall (fun ω => by
                      have := mul_nonneg hs1nn (sub_nonneg.2 (hy1 (fun i => S.D i ω) t))
                      show 0 ≤ B0 + s1 * (1 - slb_y k v (fun i => S.D i ω) t)
                      linarith))).symm
              _ = ENNReal.ofReal (B0 + s1 * (1 - ∫ ω, slb_y k v (fun i => S.D i ω) t ∂S.P)) := by
                  congr 1
                  have i1 : Integrable (fun ω => 1 - slb_y k v (fun i => S.D i ω) t) S.P :=
                    (integrable_const 1).sub (iy t)
                  have i2 : Integrable (fun ω => s1 * (1 - slb_y k v (fun i => S.D i ω) t)) S.P :=
                    i1.const_mul s1
                  rw [integral_add (integrable_const B0) i2,
                    integral_const_mul s1 (fun ω => 1 - slb_y k v (fun i => S.D i ω) t),
                    integral_sub (integrable_const 1) (iy t)]
                  simp
          · rw [← ofReal_integral_eq_lintegral_ofReal (hU_int.const_mul w)
              (Eventually.of_forall (fun ω => mul_nonneg hw.le (hU_nn ω))), integral_const_mul,
              integral_finsetSum _ (fun cc _ => iPhi cc)]
      _ ≤ ENNReal.ofReal (n * R) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hGnn t),
            ← ENNReal.ofReal_add (Finset.sum_nonneg (fun t _ => hGnn t)) hPhinn]
          apply ENNReal.ofReal_le_ofReal
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          calc ∑ t ∈ Finset.range n, ((B0 + s1 * (1 - ∫ ω, slb_y k v (fun i => S.D i ω) t ∂S.P))
                + w * ∫ ω, slb_Phi m k v (fun i => S.D i ω) t ∂S.P)
              ≤ ∑ t ∈ Finset.range n, R := by
                refine Finset.sum_le_sum (fun t _ => ?_)
                have hP := slb_Phi_int a b c v ha hb hc habc hv0 hv1 m k hkv1 θ hθ S t
                have hP' := mul_le_mul_of_nonneg_left hP hw.le
                have key : w * ((∫ ω, slb_y k v (fun i => S.D i ω) t ∂S.P) * ((b + c) ^ m * a))
                    = s1 * (∫ ω, slb_y k v (fun i => S.D i ω) t ∂S.P) := by rw [hs1]; ring
                rw [hR, hQ, hE]
                nlinarith [key, hP']
            _ = n * R := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc optCost μ m h p w ≤ avgCost S m h p w π.y := by
        unfold optCost; exact iInf₂_le S π
    _ ≤ ENNReal.ofReal R := by
        unfold avgCost
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        rw [ENNReal.inv_mul_le_iff hn0 (ENNReal.natCast_ne_top n)]
        calc _ ≤ ENNReal.ofReal (n * R) := hmain n
          _ = n * ENNReal.ofReal R := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-! ## Lower bound on the base-stock cost -/

lemma slb_packing_meas {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k)) (s : ℝ) (n : ℕ) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      exact (ih _ (by omega)).max ((ih _ (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ (fun j _ => hD _))))

lemma slb_pack_le (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (hs : 0 ≤ s)
    (n : ℕ) : packing m n d (fun _ => s) ≤ n * s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 _ n hn]; positivity
    · rw [not_lt] at hn
      rw [pr.2.1 _ n hn]
      apply max_le
      · have h1 := ih (n - 1) (by omega)
        have h2 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        nlinarith
      · have h1 := ih (n - m) (by omega)
        have h2 : windowSurplus m d (fun _ => s) (n - m) ≤ s := by
          unfold windowSurplus
          have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range m) => hd (n - m + j))
          linarith
        have h3 : ((n - m : ℕ) : ℝ) + 1 ≤ n := by
          have : n - m + 1 ≤ n := by omega
          exact_mod_cast this
        nlinarith

lemma slb_phi_expand (m K : ℕ) (hKm : K ≤ m) (s : ℝ) (d : ℕ → ℝ) (c : ℕ) :
    slb_phi m K s d c = s * (if slb_LS m d c then 1 else 0)
      - ∑ i ∈ Finset.range m, (if slb_LS m d c then d (c + i) else 0)
      + ∑ ℓ ∈ Finset.range K, ∑ j ∈ Finset.range ℓ,
          (if slb_Mod d c ℓ then (1 : ℝ) else 0)
            * (if slb_LS m d c then d (c + (m - ℓ + j)) else 0) := by
  unfold slb_phi
  by_cases hLS : slb_LS m d c
  · simp only [if_pos hLS, mul_one]
    have hgain : ∀ ℓ ∈ Finset.range K,
        (if slb_Mod d c ℓ then slb_Z m d c - slb_Z m d (c - ℓ) else 0)
          = ∑ j ∈ Finset.range ℓ, (if slb_Mod d c ℓ then (1 : ℝ) else 0)
              * d (c + (m - ℓ + j)) := by
      intro ℓ hℓ
      have hℓm : ℓ ≤ m := by have := Finset.mem_range.1 hℓ; omega
      by_cases hMod : slb_Mod d c ℓ
      · simp only [if_pos hMod, one_mul]
        have e1 := Finset.sum_range_add (fun j => d (c + j)) (m - ℓ) ℓ
        rw [show m - ℓ + ℓ = m by omega] at e1
        have e2 := Finset.sum_range_add (fun j => d (c - ℓ + j)) ℓ (m - ℓ)
        rw [show ℓ + (m - ℓ) = m by omega] at e2
        have e3 : ∑ j ∈ Finset.range ℓ, d (c - ℓ + j) = 0 :=
          Finset.sum_eq_zero (fun j hj => hMod.2.2 j (Finset.mem_range.1 hj))
        have e4 : ∑ j ∈ Finset.range (m - ℓ), d (c - ℓ + (ℓ + j))
            = ∑ j ∈ Finset.range (m - ℓ), d (c + j) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [show c - ℓ + (ℓ + j) = c + j by have := hMod.1; omega])
        have hZc : slb_Z m d c = ∑ j ∈ Finset.range m, d (c + j) := rfl
        have hZl : slb_Z m d (c - ℓ) = ∑ j ∈ Finset.range m, d (c - ℓ + j) := rfl
        rw [hZc, hZl, e1, e2, e3, e4]
        ring
      · simp [if_neg hMod]
    rw [Finset.sum_congr rfl hgain]
    rfl
  · simp [if_neg hLS]

lemma slb_phi_int (a b c v : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hv0 : 0 < v) (hv1 : v < 1) (m K : ℕ) (hKm : K ≤ m) (s : ℝ)
    (S : DemandEnv (slb_mu a b c v)) (cc : ℕ) (hcK : K ≤ cc) :
    ∫ ω, slb_phi m K s (fun j => S.D j ω) cc ∂S.P
      = s * ((b + c) ^ m * a) - m * (b * v * (b + c) ^ (m - 1) * a)
        + ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * ((a * c ^ ℓ) * (b * v * (b + c) ^ (m - 1) * a)) := by
  haveI := slb_mu_prob a b c v ha.le hb.le hc.le habc
  set P1 : S.Ω → ℝ := fun ω => ∏ u ∈ Finset.range (m + 1), slb_pLS m u (S.D (cc + u) ω)
    with hP1
  set P2 : ℕ → S.Ω → ℝ := fun i ω => ∏ u ∈ Finset.range (m + 1), slb_pD m i u (S.D (cc + u) ω)
    with hP2
  set G : ℕ → S.Ω → ℝ := fun ℓ ω => ∏ u ∈ Finset.range (ℓ + 1),
    slb_pM u (S.D (cc - ℓ - 1 + u) ω) with hG
  have hae : (fun ω => slb_phi m K s (fun j => S.D j ω) cc) =ᵐ[S.P] fun ω =>
      s * P1 ω - ∑ i ∈ Finset.range m, P2 i ω
        + ∑ ℓ ∈ Finset.range K, ∑ j ∈ Finset.range ℓ, G ℓ ω * P2 (m - ℓ + j) ω := by
    filter_upwards [slb_good a b c v S] with ω hω
    set d : ℕ → ℝ := fun j => S.D j ω with hd
    have hb' : ∀ t, 0 ≤ d t ∧ d t ≤ 1 := fun t =>
      ⟨(slb_good_bounds v hv0 hv1 _ (hω t)).1, (slb_good_bounds v hv0 hv1 _ (hω t)).2.1⟩
    rw [slb_phi_expand m K hKm s d cc]
    have e1 : P1 ω = if slb_LS m d cc then 1 else 0 := (slb_LS_prod m d cc).symm
    have e2 : ∀ i < m, P2 i ω = if slb_LS m d cc then d (cc + i) else 0 :=
      fun i hi => (slb_LSD_prod m d hb' cc i hi).symm
    have e3 : ∀ ℓ < K, G ℓ ω = if slb_Mod d cc ℓ then 1 else 0 :=
      fun ℓ hℓ => (slb_Mod_prod d cc ℓ (by omega)).symm
    rw [e1, Finset.sum_congr rfl (fun i hi => e2 i (Finset.mem_range.1 hi))]
    congr 1
    refine Finset.sum_congr rfl (fun ℓ hℓ => Finset.sum_congr rfl (fun j hj => ?_))
    have hℓ' := Finset.mem_range.1 hℓ
    have hj' := Finset.mem_range.1 hj
    rw [e3 ℓ hℓ', e2 (m - ℓ + j) (by omega)]
  have hP2int : ∀ i < m, ∫ ω, P2 i ω ∂S.P = b * v * (b + c) ^ (m - 1) * a := by
    intro i hi'
    rw [slb_block1 S cc (slb_pD m i) (slb_pD_meas m i) (m + 1),
      Finset.prod_congr rfl (fun u _ => slb_int_pD a b c v ha hb hc hv0 hv1 m i u hi'),
      Finset.prod_range_succ, if_neg (by omega), if_neg (lt_irrefl m)]
    have e : ∀ u ∈ Finset.range m, (if u = i then b * v else if u < m then b + c else a)
        = (if u = i then b * v else b + c) := by
      intro u hu
      have := Finset.mem_range.1 hu
      by_cases hui : u = i <;> simp [hui, this]
    rw [Finset.prod_congr rfl e, slb_prod_mark _ _ m i hi']
  have hGmeas : ∀ ℓ < K, Measurable[S.𝓕 cc] (G ℓ) := by
    intro ℓ hℓ
    refine Finset.measurable_prod _ (fun u hu => ?_)
    have := Finset.mem_range.1 hu
    exact (slb_pM_meas u).comp (slb_D_meas_le S _ cc (by omega))
  have hGint : ∀ ℓ, ∫ ω, G ℓ ω ∂S.P = a * c ^ ℓ := by
    intro ℓ
    rw [slb_block1 S (cc - ℓ - 1) slb_pM slb_pM_meas (ℓ + 1),
      Finset.prod_congr rfl (fun u _ => slb_int_pM a b c v ha hb hc hv0 hv1 u),
      Finset.prod_range_succ', if_pos rfl,
      Finset.prod_congr rfl (fun u _ => if_neg (Nat.succ_ne_zero u)), Finset.prod_const,
      Finset.card_range]
    ring
  have hGP2 : ∀ ℓ < K, ∀ j < ℓ, ∫ ω, G ℓ ω * P2 (m - ℓ + j) ω ∂S.P
      = (a * c ^ ℓ) * (b * v * (b + c) ^ (m - 1) * a) := by
    intro ℓ hℓ j hj
    have hi : m - ℓ + j < m := by omega
    have := slb_block S cc (G ℓ) (hGmeas ℓ hℓ) (slb_pD m (m - ℓ + j))
      (slb_pD_meas m (m - ℓ + j)) (m + 1)
    rw [this, hGint ℓ, ← slb_block1 S cc (slb_pD m (m - ℓ + j)) (slb_pD_meas m _) (m + 1)]
    rw [hP2int _ hi]
  -- integrability
  have iP1 : Integrable P1 S.P := by
    refine slb_int_bdd _ _ (slb_prod_meas S cc _ (slb_pLS_meas m) _) 1 (fun ω => ?_)
    have h2 := slb_prod_abs_le (slb_pLS m) 1 (slb_pLS_abs m) (m + 1) (fun u => S.D (cc + u) ω)
    rwa [one_pow] at h2
  have iP2 : ∀ i, Integrable (P2 i) S.P := by
    intro i
    refine slb_int_bdd _ _ (slb_prod_meas S cc _ (slb_pD_meas m i) _) 1 (fun ω => ?_)
    have h2 := slb_prod_abs_le (slb_pD m i) 1 (slb_pD_abs m i) (m + 1) (fun u => S.D (cc + u) ω)
    rwa [one_pow] at h2
  have hpM_abs : ∀ u x, |slb_pM u x| ≤ 1 := by
    intro u x; unfold slb_pM slb_Zr; split_ifs
    · exact slb_Hi_abs x
    · norm_num
    · norm_num
  have iGP2 : ∀ ℓ i, Integrable (fun ω => G ℓ ω * P2 i ω) S.P := by
    intro ℓ i
    refine slb_int_bdd _ _ ((slb_prod_meas S (cc - ℓ - 1) _ slb_pM_meas _).mul
      (slb_prod_meas S cc _ (slb_pD_meas m i) _)) 1 (fun ω => ?_)
    rw [abs_mul]
    have h1 := slb_prod_abs_le slb_pM 1 hpM_abs (ℓ + 1) (fun u => S.D (cc - ℓ - 1 + u) ω)
    have h2 := slb_prod_abs_le (slb_pD m i) 1 (slb_pD_abs m i) (m + 1) (fun u => S.D (cc + u) ω)
    rw [one_pow] at h1 h2
    calc |G ℓ ω| * |P2 i ω| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have iS2 : Integrable (fun ω => ∑ i ∈ Finset.range m, P2 i ω) S.P :=
    integrable_finsetSum _ (fun i _ => iP2 i)
  have iS3 : Integrable (fun ω => ∑ ℓ ∈ Finset.range K, ∑ j ∈ Finset.range ℓ,
      G ℓ ω * P2 (m - ℓ + j) ω) S.P :=
    integrable_finsetSum _ (fun ℓ _ => integrable_finsetSum _ (fun j _ => iGP2 ℓ _))
  have i1 : Integrable (fun ω => s * P1 ω) S.P := iP1.const_mul s
  have i12 : Integrable (fun ω => s * P1 ω - ∑ i ∈ Finset.range m, P2 i ω) S.P := i1.sub iS2
  rw [integral_congr_ae hae, integral_add i12 iS3, integral_sub i1 iS2,
    integral_const_mul s P1, integral_finsetSum _ (fun i _ => iP2 i),
    integral_finsetSum _ (fun ℓ _ => integrable_finsetSum _ (fun j _ => iGP2 ℓ _))]
  have hP1int : ∫ ω, P1 ω ∂S.P = (b + c) ^ m * a := by
    rw [slb_block1 S cc (slb_pLS m) (slb_pLS_meas m) (m + 1),
      Finset.prod_congr rfl (fun u _ => slb_int_pLS a b c v ha hb hc hv0 hv1 m u), slb_prod_LS]
  rw [hP1int, Finset.sum_congr rfl (fun i hi => hP2int i (Finset.mem_range.1 hi)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
  rw [integral_finsetSum _ (fun j _ => iGP2 ℓ _),
    Finset.sum_congr rfl (fun j hj => hGP2 ℓ (Finset.mem_range.1 hℓ) j (Finset.mem_range.1 hj)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma slb_mis_high (a b c v h p : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = 1) (hv0 : 0 < v) (hv1 : v < 1) (y : ℝ) (hy : 1 ≤ y) :
    mismatch (slb_mu a b c v) h p y = h * (y - a - b * v) := by
  unfold mismatch
  rw [slb_mu_integral a b c v ha.le hb.le hc.le]
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ y - 1), max_eq_left (by linarith : 1 - y ≤ 0),
    max_eq_right (by linarith : (0 : ℝ) ≤ y - v), max_eq_left (by linarith : v - y ≤ 0),
    max_eq_right (by linarith : (0 : ℝ) ≤ y - 0), max_eq_left (by linarith : 0 - y ≤ 0)]
  linear_combination (h * y) * habc

lemma slb_phi_bdd (m K : ℕ) (s : ℝ) (hs : 0 ≤ s) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t ∧ d t ≤ 1)
    (c : ℕ) : -((K + 1) * (m : ℝ)) ≤ slb_phi m K s d c ∧ slb_phi m K s d c ≤ s + K * m := by
  have hZ : ∀ i, 0 ≤ slb_Z m d i ∧ slb_Z m d i ≤ m := by
    intro i
    constructor
    · exact Finset.sum_nonneg (fun j _ => (hd _).1)
    · calc slb_Z m d i ≤ ∑ j ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => (hd _).2)
        _ = m := by simp
  have hg : ∀ ℓ, -(m : ℝ) ≤ (if slb_Mod d c ℓ then slb_Z m d c - slb_Z m d (c - ℓ) else 0) ∧
      (if slb_Mod d c ℓ then slb_Z m d c - slb_Z m d (c - ℓ) else 0) ≤ m := by
    intro ℓ
    have h1 := hZ c
    have h2 := hZ (c - ℓ)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    split_ifs
    · constructor <;> linarith
    · constructor <;> linarith
  have hsum1 : ∑ ℓ ∈ Finset.range K,
      (if slb_Mod d c ℓ then slb_Z m d c - slb_Z m d (c - ℓ) else 0) ≤ K * m := by
    calc _ ≤ ∑ ℓ ∈ Finset.range K, (m : ℝ) := Finset.sum_le_sum (fun ℓ _ => (hg ℓ).2)
      _ = K * m := by simp
  have hsum2 : -(K * (m : ℝ)) ≤ ∑ ℓ ∈ Finset.range K,
      (if slb_Mod d c ℓ then slb_Z m d c - slb_Z m d (c - ℓ) else 0) := by
    calc -(K * (m : ℝ)) = ∑ ℓ ∈ Finset.range K, (-(m : ℝ)) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun ℓ _ => (hg ℓ).1)
  have hK0 : (0 : ℝ) ≤ K * m := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold slb_phi
  split_ifs
  · have := hZ c
    constructor <;> nlinarith
  · constructor <;> nlinarith

lemma slb_postOrder_neg (m : ℕ) (x : ℕ → ℝ) (hx : 0 ≤ ∑ j ∈ Finset.range m, x j) (s : ℝ)
    (hs : s ≤ 0) : postOrder m x s = postOrder m x 0 := by
  funext k
  unfold postOrder
  split_ifs
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  · rfl

lemma slb_preInv_neg (m : ℕ) (d : ℕ → ℝ) (s : ℝ) (hs : s ≤ 0) :
    ∀ t, preInv m d (fun _ => s) t = preInv m d (fun _ => 0) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show ageStock m (postOrder m (preInv m d (fun _ => s) t) s) (d t)
      = ageStock m (postOrder m (preInv m d (fun _ => 0) t) 0) (d t)
    rw [ih, slb_postOrder_neg m _ (Finset.sum_nonneg (fun j _ => slb_preInv_nonneg m d _ t j)) s hs]

lemma slb_cost_neg (m : ℕ) (h p w : ℝ) (d : ℕ → ℝ) (s : ℝ) (hs : s ≤ 0) (t : ℕ) :
    periodCost m h p w d (fun _ => s) t = periodCost m h p w d (fun _ => 0) t := by
  have hpost : postInv m d (fun _ => s) t = postInv m d (fun _ => 0) t := by
    show postOrder m (preInv m d (fun _ => s) t) s = postOrder m (preInv m d (fun _ => 0) t) 0
    rw [slb_preInv_neg m d s hs t]
    exact slb_postOrder_neg m _ (Finset.sum_nonneg (fun j _ => slb_preInv_nonneg m d _ t j)) s hs
  unfold periodCost stockAfterOrder expiry
  rw [hpost]

lemma slb_avg_neg {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w : ℝ) (s : ℝ) (hs : s ≤ 0) :
    avgCost S m h p w (fun _ _ => s) = avgCost S m h p w (fun _ _ => 0) := by
  unfold avgCost
  congr 1
  funext n
  congr 1
  refine lintegral_congr (fun ω => Finset.sum_congr rfl (fun t _ => ?_))
  rw [slb_cost_neg m h p w _ s hs t]

theorem slb_menu_lower (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w)
    (a b c v : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hv0 : 0 < v) (hv1 : v < 1) (m K : ℕ) (hm : 1 ≤ m) (hKm : K ≤ m)
    (hslope : h * (b + c) - p * a = -(w * a * (b + c) ^ m)) :
    ENNReal.ofReal (h * (b + c - b * v) + w * a * (b + c) ^ m
        - w * (m * (b * v * (b + c) ^ (m - 1) * a))
        + w * ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * ((a * c ^ ℓ) * (b * v * (b + c) ^ (m - 1) * a)))
      ≤ menuCost (slb_mu a b c v) m h p w 1 := by
  haveI := slb_mu_prob a b c v ha.le hb.le hc.le habc
  set μ := slb_mu a b c v with hμ
  set X' := ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * ((a * c ^ ℓ) * (b * v * (b + c) ^ (m - 1) * a))
    with hX'
  have hμ0 : μ (Set.Iio 0) = 0 := slb_mu_Iio a b c v hv0.le
  have hint : Integrable id μ := slb_mu_integrable a b c v id
  have hconst : ∀ (S : DemandEnv μ) (s : ℝ), 0 ≤ s →
      ENNReal.ofReal (h * (b + c - b * v) + w * a * (b + c) ^ m
        - w * (m * (b * v * (b + c) ^ (m - 1) * a)) + w * X')
        ≤ avgCost S m h p w (fun _ _ => s) := by
    intro S s hs
    obtain ⟨W, hT, hC⟩ := base_stock_average_cost μ hμ0 hint m hm h p w hh hp hw.le S s hs
    rw [hC]
    apply ENNReal.ofReal_le_ofReal
    set V0 := s * ((b + c) ^ m * a) - m * (b * v * (b + c) ^ (m - 1) * a) + X' with hV0
    have iphi : ∀ cc, Integrable (fun ω => slb_phi m K s (fun j => S.D j ω) cc) S.P := by
      intro cc
      refine (integrable_const (s + (K + 1) * (m : ℝ))).mono'
        ((slb_phi_meas_path m K s cc).comp (slb_path_meas S)).aestronglyMeasurable ?_
      filter_upwards [slb_good a b c v S] with ω hω
      have hb' : ∀ t, 0 ≤ S.D t ω ∧ S.D t ω ≤ 1 := fun t =>
        ⟨(slb_good_bounds v hv0 hv1 _ (hω t)).1, (slb_good_bounds v hv0 hv1 _ (hω t)).2.1⟩
      have := slb_phi_bdd m K s hs (fun j => S.D j ω) hb' cc
      rw [Real.norm_eq_abs, abs_le]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      constructor <;> nlinarith [this.1, this.2]
    have hlow : ∀ cc, -((K + 1) * (m : ℝ)) ≤ ∫ ω, slb_phi m K s (fun j => S.D j ω) cc ∂S.P := by
      intro cc
      calc -((K + 1) * (m : ℝ)) = ∫ ω, -((K + 1) * (m : ℝ)) ∂S.P := by simp
        _ ≤ _ := by
          refine integral_mono_ae (integrable_const _) (iphi cc) ?_
          filter_upwards [slb_good a b c v S] with ω hω
          have hb' : ∀ t, 0 ≤ S.D t ω ∧ S.D t ω ≤ 1 := fun t =>
            ⟨(slb_good_bounds v hv0 hv1 _ (hω t)).1,
              (slb_good_bounds v hv0 hv1 _ (hω t)).2.1⟩
          exact (slb_phi_bdd m K s hs (fun j => S.D j ω) hb' cc).1
    have hbound : ∀ n, m + K ≤ n → ((n : ℝ) - m - K) * V0 - K * ((K + 1) * m)
        ≤ ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P := by
      intro n hn
      have iP : Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => s)) S.P := by
        refine (integrable_const ((n : ℝ) * s)).mono'
          (slb_packing_meas m hm S.D (slb_D_meas S) s n).aestronglyMeasurable ?_
        filter_upwards [slb_good a b c v S] with ω hω
        have hd0 : ∀ t, 0 ≤ S.D t ω := fun t => (slb_good_bounds v hv0 hv1 _ (hω t)).1
        rw [Real.norm_eq_abs, abs_of_nonneg (slb_pack_nonneg m hm _ _ n)]
        exact slb_pack_le m hm _ hd0 s hs n
      have h1 : ∑ cc ∈ Finset.range (n - m), ∫ ω, slb_phi m K s (fun j => S.D j ω) cc ∂S.P
          ≤ ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P := by
        rw [← integral_finsetSum _ (fun cc _ => iphi cc)]
        exact integral_mono (integrable_finsetSum _ (fun cc _ => iphi cc)) iP
          (fun ω => slb_pack_lower m K hm s (fun j => S.D j ω) n)
      have h2 : ∑ cc ∈ Finset.range (n - m), ∫ ω, slb_phi m K s (fun j => S.D j ω) cc ∂S.P
          = ∑ cc ∈ Finset.range K, ∫ ω, slb_phi m K s (fun j => S.D j ω) cc ∂S.P
            + ∑ cc ∈ Finset.Ico K (n - m), ∫ ω, slb_phi m K s (fun j => S.D j ω) cc ∂S.P :=
        (Finset.sum_range_add_sum_Ico _ (by omega)).symm
      have h3 : ∑ cc ∈ Finset.Ico K (n - m), ∫ ω, slb_phi m K s (fun j => S.D j ω) cc ∂S.P
          = ((n : ℝ) - m - K) * V0 := by
        rw [Finset.sum_congr rfl (fun cc hcc => slb_phi_int a b c v ha hb hc habc hv0 hv1 m K
          hKm s S cc (Finset.mem_Ico.1 hcc).1), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have h4 : -(K * ((K + 1) * (m : ℝ)))
          ≤ ∑ cc ∈ Finset.range K, ∫ ω, slb_phi m K s (fun j => S.D j ω) cc ∂S.P := by
        calc -(K * ((K + 1) * (m : ℝ))) = ∑ cc ∈ Finset.range K, (-((K + 1) * (m : ℝ))) := by
              simp
          _ ≤ _ := Finset.sum_le_sum (fun cc _ => hlow cc)
      linarith
    have hW : V0 ≤ W := by
      have hlim : Tendsto (fun n : ℕ => (((n : ℝ) - m - K) * V0 - K * ((K + 1) * m)) / n)
          atTop (nhds V0) := by
        have h1 : Tendsto (fun n : ℕ => V0 - ((m + K) * V0 + K * ((K + 1) * m)) / (n : ℝ))
            atTop (nhds (V0 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (n : ℝ) ≠ 0 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        field_simp
        ring
      refine le_of_tendsto_of_tendsto hlim hT ?_
      filter_upwards [eventually_ge_atTop (m + K)] with n hn
      exact div_le_div_of_nonneg_right (hbound n hn) (Nat.cast_nonneg n)
    have hg : h * (b + c - b * v) + w * a * (b + c) ^ m * (1 - s) ≤ mismatch μ h p s := by
      rcases le_or_gt s 1 with hs1 | hs1
      · rw [slb_mis_formula a b c v h p w ha hb hc m hslope s hs hs1]
        have : 0 ≤ b * (h + p) * max 0 (v - s) := by positivity
        linarith
      · rw [slb_mis_high a b c v h p ha hb hc habc hv0 hv1 s hs1.le]
        have h1 : 0 ≤ w * a * (b + c) ^ m := by positivity
        have h2 : w * a * (b + c) ^ m * (1 - s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
        have h3 : b + c = 1 - a := by linarith
        nlinarith
    have hWw := mul_le_mul_of_nonneg_left hW hw.le
    have key : w * a * (b + c) ^ m * (1 - s) + w * (s * ((b + c) ^ m * a))
        = w * a * (b + c) ^ m := by ring
    rw [hV0] at hWw
    nlinarith [hWw, key, hg]
  unfold menuCost
  refine le_iInf (fun S => le_iInf (fun T => le_iInf (fun hT => le_iInf (fun π =>
    le_iInf (fun hπ => ?_)))))
  obtain ⟨ω0⟩ := nonempty_of_isProbabilityMeasure S.P
  set s := π.y 0 ω0 with hs_def
  have hy : π.y = fun _ _ => s := by
    funext t ω
    exact Finset.card_le_one.1 hT _ (hπ t ω) _ (hπ 0 ω0)
  rw [hy]
  rcases le_or_gt 0 s with hs | hs
  · exact hconst S s hs
  · rw [slb_avg_neg S m h p w s hs.le]
    exact hconst S 0 le_rfl

/-! ## Real analysis: choice of the parameters and asymptotics -/

/-- The sharp constant: choose `ε` and `K`. -/
lemma slb_choose_eps (ρ δ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∃ K : ℕ, (1 - δ) * ρ <
      (1 - ε) * (1 - ρ) ^ 2 * ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * (ρ * (1 - ε)) ^ ℓ := by
  have hden : (1 - ρ * (1 - 0)) ^ 2 ≠ 0 := by
    have : 0 < 1 - ρ * (1 - 0) := by linarith
    positivity
  have h1 : Tendsto (fun ε : ℝ => (1 - ε) * (1 - ρ) ^ 2 * (ρ * (1 - ε)))
      (𝓝 0) (𝓝 ((1 - 0) * (1 - ρ) ^ 2 * (ρ * (1 - 0)))) :=
    ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds).mul
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id))
  have h2 : Tendsto (fun ε : ℝ => (1 - ρ * (1 - ε)) ^ 2) (𝓝 0) (𝓝 ((1 - ρ * (1 - 0)) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id))).pow 2
  have h3 := h1.div h2 hden
  have hval : (1 - 0) * (1 - ρ) ^ 2 * (ρ * (1 - 0)) / (1 - ρ * (1 - 0)) ^ 2 = ρ := by
    rw [show (1 - 0) * (1 - ρ) ^ 2 * (ρ * (1 - 0)) = ρ * (1 - ρ * (1 - 0)) ^ 2 by ring,
      mul_div_assoc, div_self hden, mul_one]
  rw [hval] at h3
  have hlt : (1 - δ) * ρ < ρ := by nlinarith
  have hev := h3.eventually_const_lt hlt
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := min (r / 2) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεr : dist ε 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hf := hr hεr
  refine ⟨ε, hε0, hε1, ?_⟩
  set x := ρ * (1 - ε) with hx
  have hx0 : 0 ≤ x := by rw [hx]; nlinarith
  have hx1 : x < 1 := by rw [hx]; nlinarith
  have hsum : Tendsto (fun K : ℕ => ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * x ^ ℓ) atTop
      (𝓝 (x / (1 - x) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)).tendsto_sum_nat
  have hsum2 := (tendsto_const_nhds (x := (1 - ε) * (1 - ρ) ^ 2)).mul hsum
  have hval2 : (1 - ε) * (1 - ρ) ^ 2 * (x / (1 - x) ^ 2)
      = (1 - ε) * (1 - ρ) ^ 2 * (ρ * (1 - ε)) / (1 - ρ * (1 - ε)) ^ 2 := by
    rw [hx]; ring
  rw [hval2] at hsum2
  obtain ⟨K, hK⟩ := (hsum2.eventually_const_lt hf).exists
  exact ⟨K, hK⟩

/-- The root `q` of `(p + h)(ρ - q) = w (1 - q) q^m` in `(0, ρ)`. -/
lemma slb_root (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) (m : ℕ) (hm : 1 ≤ m) :
    ∃ q : ℝ, 0 < q ∧ q < p / (p + h) ∧ (p + h) * (p / (p + h) - q) = w * (1 - q) * q ^ m := by
  set ρ := p / (p + h) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  set φ : ℝ → ℝ := fun q => (p + h) * (ρ - q) - w * (1 - q) * q ^ m with hφ
  have hcont : ContinuousOn φ (Set.Icc 0 ρ) := by
    apply Continuous.continuousOn
    exact (continuous_const.mul (continuous_const.sub continuous_id)).sub
      ((continuous_const.mul (continuous_const.sub continuous_id)).mul (continuous_pow m))
  have h0 : φ 0 = p := by
    simp only [hφ]
    rw [zero_pow (by omega), hρ]
    field_simp
    ring
  have hρv : φ ρ = -(w * (1 - ρ) * ρ ^ m) := by simp [hφ]
  have hmem : (0 : ℝ) ∈ Set.Ioo (φ ρ) (φ 0) := by
    rw [h0, hρv]
    constructor
    · have : 0 < w * (1 - ρ) * ρ ^ m := by
        have : 0 < 1 - ρ := by linarith
        positivity
      linarith
    · exact hp
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := intermediate_value_Ioo' hρ0.le hcont hmem
  refine ⟨q, hq0, hq1, ?_⟩
  simp only [hφ] at hq
  linarith

/-- The final real-number step. -/
lemma slb_final_real (h w δ ρ q L E X U1 T G : ℝ) (m : ℕ) (hm : 1 ≤ m) (hh : 0 < h)
    (hw : 0 < w) (hδ : δ ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hρ0 : 0 ≤ ρ)
    (hL : L ≤ h * ρ + w * ρ ^ m) (hE0 : 0 ≤ E) (hE : m * E ≤ q ^ m * T)
    (hX : q ^ m * G ≤ m * X) (hU : ρ ^ m ≤ U1 * q ^ m) (hT0 : 0 ≤ T) (hU0 : 0 ≤ U1)
    (hFG : (1 - δ) * U1 * (h * ρ + w * ρ ^ m + w * T) / h + T ≤ G) :
    (1 - δ) * (w / (m * h) * ρ ^ m) * (L + w * E) ≤ w * X - w * E := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hqm : 0 < q ^ m := pow_pos hq0 m
  have hqm1 : q ^ m ≤ 1 := pow_le_one₀ hq0.le hq1
  have hδ0 : 0 ≤ 1 - δ := by linarith
  -- E ≤ q^m T / m ≤ T
  have hE' : E ≤ T := by
    have : m * E ≤ m * T := by nlinarith
    nlinarith
  -- bound the left side
  have hLE : L + w * E ≤ h * ρ + w * ρ ^ m + w * T := by nlinarith
  have hρm : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
  have hLE0 : 0 ≤ h * ρ + w * ρ ^ m + w * T := by positivity
  have step1 : (1 - δ) * (w / (m * h) * ρ ^ m) * (L + w * E)
      ≤ (1 - δ) * (w / (m * h) * ρ ^ m) * (h * ρ + w * ρ ^ m + w * T) := by
    apply mul_le_mul_of_nonneg_left hLE
    positivity
  have step2 : (1 - δ) * (w / (m * h) * ρ ^ m) * (h * ρ + w * ρ ^ m + w * T)
      ≤ (1 - δ) * (w / (m * h) * (U1 * q ^ m)) * (h * ρ + w * ρ ^ m + w * T) := by
    apply mul_le_mul_of_nonneg_right _ hLE0
    apply mul_le_mul_of_nonneg_left _ hδ0
    apply mul_le_mul_of_nonneg_left hU
    positivity
  have step3 : (1 - δ) * (w / (m * h) * (U1 * q ^ m)) * (h * ρ + w * ρ ^ m + w * T)
      = w * q ^ m / m * ((1 - δ) * U1 * (h * ρ + w * ρ ^ m + w * T) / h) := by
    field_simp
  have step4 : w * q ^ m / m * ((1 - δ) * U1 * (h * ρ + w * ρ ^ m + w * T) / h)
      ≤ w * q ^ m / m * (G - T) := by
    apply mul_le_mul_of_nonneg_left (by linarith)
    positivity
  have step5 : w * q ^ m / m * (G - T) ≤ w * X - w * E := by
    have e1 : w * q ^ m / m * (G - T) = w * (q ^ m * G) / m - w * (q ^ m * T) / m := by ring
    rw [e1]
    have e2 : w * (q ^ m * G) / m ≤ w * X := by
      rw [div_le_iff₀ hm0]; nlinarith
    have e3 : w * E ≤ w * (q ^ m * T) / m := by
      rw [le_div_iff₀ hm0]; nlinarith
    linarith
  linarith

/-- Chernoff-type bound for the excess charge of the adaptive policy. -/
lemma slb_chernoff_real (ε q ρ a : ℝ) (m k : ℕ) (hm : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hq0 : 0 < q) (hqρ : q ≤ ρ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (m : ℝ) * (Real.exp (-((m * ε ^ 2 / (1 - ε)) * (1 - k * ((1 - ε) / (m * ε)))))
        / (m * ε ^ 2 / (1 - ε))
        * ((q * ε * Real.exp ((m * ε ^ 2 / (1 - ε)) * ((1 - ε) / (m * ε))) + q * (1 - ε)) ^ m
          * a) + (q * ε + q * (1 - ε)) ^ (m + k + 1))
      ≤ q ^ m * ((1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * k) + m * ρ ^ (k + 1)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  set θ := m * ε ^ 2 / (1 - ε) with hθ
  set v := (1 - ε) / (m * ε) with hv
  have hθv : θ * v = ε := by rw [hθ, hv]; field_simp
  have hθ0 : 0 < θ := by positivity
  have hθk : θ * (1 - k * v) = θ - ε * k := by
    rw [mul_sub, mul_one, show θ * (k * v) = k * (θ * v) by ring, hθv]; ring
  have hbase : q * ε * Real.exp (θ * v) + q * (1 - ε) = q * (1 + ε * (Real.exp ε - 1)) := by
    rw [hθv]; ring
  have hbc : q * ε + q * (1 - ε) = q := by ring
  have hexp1 : Real.exp ε - 1 ≤ ε + ε ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := ε) (by rw [abs_of_pos hε0]; linarith)
    have := (abs_le.1 this).2
    linarith
  have hexp0 : 0 ≤ Real.exp ε - 1 := by have := Real.add_one_le_exp ε; linarith
  have hP0 : 0 ≤ (1 + ε * (Real.exp ε - 1)) ^ m := by positivity
  have hpow : (1 + ε * (Real.exp ε - 1)) ^ m ≤ Real.exp (m * (ε ^ 2 + ε ^ 3)) := by
    calc (1 + ε * (Real.exp ε - 1)) ^ m ≤ (Real.exp (ε * (Real.exp ε - 1))) ^ m := by
          apply pow_le_pow_left₀ (by positivity)
          have := Real.add_one_le_exp (ε * (Real.exp ε - 1))
          linarith
      _ = Real.exp (m * (ε * (Real.exp ε - 1))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (m * (ε ^ 2 + ε ^ 3)) := by
          apply Real.exp_le_exp.2
          apply mul_le_mul_of_nonneg_left _ hm0.le
          nlinarith
  have hθbig : m * (ε ^ 2 + ε ^ 3) - θ ≤ -(m * ε ^ 4) := by
    have h2 : m * ε ^ 2 * (1 + ε + ε ^ 2) ≤ θ := by
      rw [hθ, le_div_iff₀ h1ε]
      have : (1 + ε + ε ^ 2) * (1 - ε) ≤ 1 := by nlinarith [pow_pos hε0 3]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ m * ε ^ 2)]
    nlinarith
  have hmθ : (m : ℝ) / θ = (1 - ε) / ε ^ 2 := by rw [hθ]; field_simp
  have hA0 : 0 ≤ (1 - ε) / ε ^ 2 := by positivity
  rw [hbase, hbc, mul_pow, hθk]
  have hq_split : q ^ (m + k + 1) = q ^ m * q ^ (k + 1) := by rw [← pow_add]; ring_nf
  have hqk : q ^ (k + 1) ≤ ρ ^ (k + 1) := pow_le_pow_left₀ hq0.le hqρ _
  have hqm0 : 0 < q ^ m := pow_pos hq0 m
  have hX1 : Real.exp (-(θ - ε * k)) * (1 + ε * (Real.exp ε - 1)) ^ m
      ≤ Real.exp (-(m * ε ^ 4) + ε * k) := by
    calc Real.exp (-(θ - ε * k)) * (1 + ε * (Real.exp ε - 1)) ^ m
        ≤ Real.exp (-(θ - ε * k)) * Real.exp (m * (ε ^ 2 + ε ^ 3)) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-(θ - ε * k) + m * (ε ^ 2 + ε ^ 3)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(m * ε ^ 4) + ε * k) := Real.exp_le_exp.2 (by linarith)
  have e1 : (m : ℝ) * (Real.exp (-(θ - ε * k)) / θ * (q ^ m * (1 + ε * (Real.exp ε - 1)) ^ m * a)
      + q ^ m * q ^ (k + 1))
      = (1 - ε) / ε ^ 2 * (Real.exp (-(θ - ε * k)) * (1 + ε * (Real.exp ε - 1)) ^ m)
          * (q ^ m * a) + m * (q ^ m * q ^ (k + 1)) := by
    rw [← hmθ]; field_simp
  rw [hq_split, e1]
  have t1 : (1 - ε) / ε ^ 2 * (Real.exp (-(θ - ε * k)) * (1 + ε * (Real.exp ε - 1)) ^ m)
      * (q ^ m * a) ≤ (1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * k) * q ^ m := by
    have hqa : q ^ m * a ≤ q ^ m := by nlinarith
    have hX0 : 0 ≤ Real.exp (-(θ - ε * k)) * (1 + ε * (Real.exp ε - 1)) ^ m := by positivity
    calc (1 - ε) / ε ^ 2 * (Real.exp (-(θ - ε * k)) * (1 + ε * (Real.exp ε - 1)) ^ m)
          * (q ^ m * a)
        ≤ (1 - ε) / ε ^ 2 * (Real.exp (-(θ - ε * k)) * (1 + ε * (Real.exp ε - 1)) ^ m)
          * q ^ m := mul_le_mul_of_nonneg_left hqa (by positivity)
      _ ≤ (1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * k) * q ^ m := by
          apply mul_le_mul_of_nonneg_right _ hqm0.le
          exact mul_le_mul_of_nonneg_left hX1 hA0
  have t2 : (m : ℝ) * (q ^ m * q ^ (k + 1)) ≤ m * (q ^ m * ρ ^ (k + 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqk hqm0.le) hm0.le
  nlinarith

lemma slb_tendsto_sqrt : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.2 (fun N => ⟨N * N, fun m hm => Nat.le_sqrt.2 hm⟩)

lemma slb_tendsto_T (ε ρ : ℝ) (hε0 : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun m : ℕ => (1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * (Nat.sqrt m))
      + m * ρ ^ (Nat.sqrt m + 1)) atTop (𝓝 0) := by
  have hA : Tendsto (fun m : ℕ => -(m * ε ^ 4) + ε * (Nat.sqrt m)) atTop atBot := by
    have hlin : Tendsto (fun m : ℕ => -((ε ^ 4 / 2) * (m : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
    refine tendsto_atBot_mono' atTop ?_ hlin
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / ε ^ 3)
    filter_upwards [eventually_ge_atTop (N * N)] with m hm
    have hs : N ≤ Nat.sqrt m := Nat.le_sqrt.2 hm
    have hss : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
    have hs' : (2 / ε ^ 3 : ℝ) ≤ Nat.sqrt m := le_trans hN (by exact_mod_cast hs)
    have hss' : ((Nat.sqrt m : ℝ)) * (Nat.sqrt m) ≤ m := by exact_mod_cast hss
    have hε3 : 0 < ε ^ 3 := by positivity
    have h2 : 2 ≤ ε ^ 3 * (Nat.sqrt m : ℝ) := by
      rw [div_le_iff₀ hε3] at hs'; linarith
    have hsq0 : (0 : ℝ) ≤ Nat.sqrt m := Nat.cast_nonneg _
    have h3 : ε * (Nat.sqrt m : ℝ) * 2 ≤ ε * (Nat.sqrt m) * (ε ^ 3 * Nat.sqrt m) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : ε * (Nat.sqrt m : ℝ) * (ε ^ 3 * Nat.sqrt m)
        = ε ^ 4 * ((Nat.sqrt m : ℝ) * Nat.sqrt m) := by ring
    have h5 : ε ^ 4 * ((Nat.sqrt m : ℝ) * Nat.sqrt m) ≤ ε ^ 4 * m :=
      mul_le_mul_of_nonneg_left hss' (by positivity)
    linarith
  have h1 : Tendsto (fun m : ℕ => (1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * (Nat.sqrt m)))
      atTop (𝓝 ((1 - ε) / ε ^ 2 * 0)) :=
    tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hA)
  rw [mul_zero] at h1
  have hg : Tendsto (fun j : ℕ => (j : ℝ) ^ 2 * ρ ^ j) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rw [abs_of_pos hρ0]; exact hρ1)
  have hsq1 : Tendsto (fun m : ℕ => Nat.sqrt m + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp slb_tendsto_sqrt
  have hg' := hg.comp hsq1
  have h2 : Tendsto (fun m : ℕ => (m : ℝ) * ρ ^ (Nat.sqrt m + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => by positivity) (fun m => ?_) hg'
    simp only [Function.comp]
    have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
    have : (m : ℝ) ≤ ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hlt.le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  simpa using h1.add h2

/-! ## Final assembly -/

lemma slb_goal (C1 Cs : ℝ≥0∞) (A B Qv : ℝ) (hB : 0 < B) (hA : 0 ≤ A)
    (hC1 : ENNReal.ofReal A ≤ C1) (hCs : Cs ≤ ENNReal.ofReal B) (hCs0 : Cs ≠ 0)
    (hC1t : C1 ≠ ⊤) (hineq : Qv * B ≤ A - B) : Qv ≤ (C1 / Cs).toReal - 1 := by
  have h1 : ENNReal.ofReal A / ENNReal.ofReal B ≤ C1 / Cs := ENNReal.div_le_div hC1 hCs
  have h2 : ENNReal.ofReal A / ENNReal.ofReal B = ENNReal.ofReal (A / B) :=
    (ENNReal.ofReal_div_of_pos hB).symm
  have hne : C1 / Cs ≠ ⊤ := (ENNReal.div_lt_top hC1t hCs0).ne
  have h3 : A / B ≤ (C1 / Cs).toReal := by
    rw [h2] at h1
    have := ENNReal.toReal_mono hne h1
    rwa [ENNReal.toReal_ofReal (div_nonneg hA hB.le)] at this
  have h4 : Qv ≤ A / B - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hB]
    linarith
  linarith

lemma slb_S_mono (K : ℕ) (y y' : ℝ) (hy : 0 ≤ y) (hyy : y ≤ y') :
    ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * y ^ ℓ ≤ ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * y' ^ ℓ :=
  Finset.sum_le_sum (fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyy ℓ)
    (Nat.cast_nonneg ℓ))

lemma slb_S_nonneg (K : ℕ) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * y ^ ℓ :=
  Finset.sum_nonneg (fun ℓ _ => by positivity)

lemma slb_U_real (ρ q y : ℝ) (m : ℕ) (hρ0 : 0 ≤ ρ) (hy1 : y ≤ 1) (hmy : (m : ℝ) * y < 1)
    (hqy : ρ * (1 - y) ≤ q) : ρ ^ m ≤ 1 / (1 - m * y) * q ^ m := by
  have hpos : 0 < 1 - (m : ℝ) * y := by linarith
  have hB : 1 + (m : ℝ) * (-y) ≤ (1 + -y) ^ m := one_add_le_pow_of_two_add_nonneg (by linarith) m
  have h1 : (ρ * (1 - y)) ^ m ≤ q ^ m := pow_le_pow_left₀ (mul_nonneg hρ0 (by linarith)) hqy m
  have h3 : ρ ^ m * (1 - (m : ℝ) * y) ≤ ρ ^ m * (1 - y) ^ m := by
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ0 m)
    have e : (1 + -y) = 1 - y := by ring
    rw [e] at hB
    linarith
  rw [mul_pow] at h1
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
  linarith

lemma slb_per_m (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) (ρ : ℝ)
    (hρ : ρ = p / (p + h)) (δ' ε : ℝ) (hδ'1 : δ' ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (K N m : ℕ) (hN : (2 / ε : ℝ) ≤ N) (hmN : N * N ≤ m) (hmK : K ≤ m) (hm4 : 4 ≤ m)
    (hmx1m : (m : ℝ) * (w * ρ ^ m / p) < 1)
    (hFGm : (1 - δ') * (1 / (1 - m * (w * ρ ^ m / p))) * (h * ρ + w * ρ ^ m + w * ((1 - ε) / ε ^ 2
      * Real.exp (-(m * ε ^ 4) + ε * (Nat.sqrt m)) + m * ρ ^ (Nat.sqrt m + 1))) / h
      + ((1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * (Nat.sqrt m)) + m * ρ ^ (Nat.sqrt m + 1))
      < (1 - ε) * (1 - ρ) ^ 2 * ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * (ρ * (1 - w * ρ ^ m / p) * (1 - ε)) ^ ℓ) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧ Integrable id μ ∧
      optCost μ m h p w ≠ 0 ∧ (1 - δ') * (w / (m * h) * ρ ^ m)
        ≤ (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1 := by
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  have hρp : ρ * (p + h) = p := by rw [hρ]; field_simp
  have hm22 : 2 * 2 ≤ m := by omega
  set S : ℝ → ℝ := fun y => ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * y ^ ℓ with hS
  set xm := w * ρ ^ m / p with hxm
  set Tm := (1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * (Nat.sqrt m))
    + m * ρ ^ (Nat.sqrt m + 1) with hTm
  set U1m := 1 / (1 - m * xm) with hU1m
  set Gm := (1 - ε) * (1 - ρ) ^ 2 * S (ρ * (1 - xm) * (1 - ε)) with hGm
  -- the natural-number facts
  have hm1 : 1 ≤ m := by omega
  have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmr0 : (0 : ℝ) < m := by linarith
  set k := Nat.sqrt m with hk
  have hk2 : 2 ≤ k := Nat.le_sqrt.2 hm22
  have hkk : k * k ≤ m := Nat.sqrt_le m
  have hk1 : 1 ≤ k := by omega
  have hkm : k + 2 ≤ m := by nlinarith
  have hkN : N ≤ k := Nat.le_sqrt.2 hmN
  have hkr : (2 / ε : ℝ) ≤ k := le_trans hN (by exact_mod_cast hkN)
  have hkkr : (k : ℝ) * k ≤ m := by exact_mod_cast hkk
  -- the middle demand value
  set v := (1 - ε) / (m * ε) with hv
  have hv0 : 0 < v := by rw [hv]; apply div_pos (by linarith); positivity
  have hkε : 2 ≤ (k : ℝ) * ε := by rw [div_le_iff₀ hε0] at hkr; linarith
  have hkv : ((k : ℝ) + 1) * v ≤ 1 := by
    rw [hv, mul_div_assoc', div_le_one (by positivity)]
    have : ((k : ℝ) + 1) ≤ m * ε := by
      have h1 : (k : ℝ) * (k * ε) ≤ m * ε := by
        have := mul_le_mul_of_nonneg_right hkkr hε0.le
        linarith [this]
      have h2 : (k : ℝ) * 2 ≤ k * (k * ε) := mul_le_mul_of_nonneg_left hkε (by positivity)
      have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    nlinarith
  have hv1 : v < 1 := by
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hmεv : (m : ℝ) * ε * v = 1 - ε := by rw [hv]; field_simp
  -- the root `q`
  obtain ⟨q, hq0, hqρ, hqeq⟩ := slb_root h p w hh hp hw m hm1
  rw [← hρ] at hqρ
  have hq1 : q < 1 := lt_trans hqρ hρ1
  set a := 1 - q with ha_def
  set b := q * ε with hb_def
  set c := q * (1 - ε) with hc_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hb : 0 < b := by positivity
  have hc : 0 < c := by rw [hc_def]; apply mul_pos hq0; linarith
  have habc : a + b + c = 1 := by rw [ha_def, hb_def, hc_def]; ring
  have hbc : b + c = q := by rw [hb_def, hc_def]; ring
  have hslope : h * (b + c) - p * a = -(w * a * (b + c) ^ m) := by
    rw [hbc, ha_def]
    have h0 : (p + h) * (p / (p + h)) = p := by field_simp
    have h1 : (p + h) * (p / (p + h) - q) = p - (p + h) * q := by rw [mul_sub, h0]
    rw [h1] at hqeq
    linear_combination (-1 : ℝ) * hqeq
  set θ := (m : ℝ) * ε ^ 2 / (1 - ε) with hθ
  have hθ0 : 0 < θ := by rw [hθ]; apply div_pos (by positivity); linarith
  have hupper := slb_opt_upper h p w hh hp hw a b c v ha hb hc habc hv0 hv1 m k hm1 hk1 hkm
    hkv θ hθ0 hslope
  have hlower := slb_menu_lower h p w hh hp hw a b c v ha hb hc habc hv0 hv1 m K hm1 hmK hslope
  set L := h * (b + c - b * v) + w * a * (b + c) ^ m - w * (m * (b * v * (b + c) ^ (m - 1) * a))
    with hL
  set E' := Real.exp (-(θ * (1 - k * v))) / θ * ((b * Real.exp (θ * v) + c) ^ m * a)
    + (b + c) ^ (m + k + 1) with hE'
  set X' := ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * ((a * c ^ ℓ) * (b * v * (b + c) ^ (m - 1) * a))
    with hX'
  haveI := slb_mu_prob a b c v ha.le hb.le hc.le habc
  -- the base cost and its bounds
  have hqq : q * q ^ (m - 1) = q ^ m := by
    rw [← pow_succ']; congr 1; omega
  have hLeq : L = h * q * (1 - ε * v) + w * a * q ^ m * ε := by
    rw [hL, hbc]
    have e : (m : ℝ) * (b * v * q ^ (m - 1) * a) = (1 - ε) * q ^ m * a := by
      rw [hb_def]
      calc (m : ℝ) * (q * ε * v * q ^ (m - 1) * a) = ((m : ℝ) * ε * v) * (q * q ^ (m - 1)) * a := by
            ring
        _ = (1 - ε) * q ^ m * a := by rw [hmεv, hqq]
    rw [e, hb_def]
    ring
  have hev0 : 0 ≤ ε * v := mul_nonneg hε0.le hv0.le
  have hεv : ε * v ≤ 1 / 2 := by
    have h1 : (m : ℝ) * (ε * v) = 1 - ε := by rw [← hmεv]; ring
    have hm4r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    have h2 : 4 * (ε * v) ≤ (m : ℝ) * (ε * v) := mul_le_mul_of_nonneg_right hm4r hev0
    linarith
  have hqm : q ^ m ≤ ρ ^ m := pow_le_pow_left₀ hq0.le hqρ.le m
  have hqm0 : 0 < q ^ m := pow_pos hq0 m
  have hLpos : 0 < L := by
    rw [hLeq]
    have h1 : 0 < h * q * (1 - ε * v) := by
      apply mul_pos (mul_pos hh hq0); linarith
    have h2 : 0 ≤ w * a * q ^ m * ε := by positivity
    linarith
  have hLle : L ≤ h * ρ + w * ρ ^ m := by
    rw [hLeq]
    have h1 : h * q * (1 - ε * v) ≤ h * ρ := by
      have h3 : q * (1 - ε * v) ≤ q := mul_le_of_le_one_right hq0.le (by linarith)
      have h4 : h * (q * (1 - ε * v)) ≤ h * ρ :=
        mul_le_mul_of_nonneg_left (le_trans h3 hqρ.le) hh.le
      calc h * q * (1 - ε * v) = h * (q * (1 - ε * v)) := by ring
        _ ≤ h * ρ := h4
    have h2 : w * a * q ^ m * ε ≤ w * ρ ^ m := by
      have ha1 : a ≤ 1 := by rw [ha_def]; linarith
      have h5 : a * q ^ m * ε ≤ ρ ^ m := by
        calc a * q ^ m * ε ≤ 1 * q ^ m * 1 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right ha1 hqm0.le) (by linarith) hε0.le
                (by positivity)
          _ ≤ ρ ^ m := by rw [one_mul, mul_one]; exact hqm
      calc w * a * q ^ m * ε = w * (a * q ^ m * ε) := by ring
        _ ≤ w * ρ ^ m := mul_le_mul_of_nonneg_left h5 hw.le
    linarith
  -- the excess charge
  have hE0 : 0 ≤ E' := by rw [hE']; positivity
  have hEb : (m : ℝ) * E' ≤ q ^ m * Tm := by
    have := slb_chernoff_real ε q ρ a m k hm1 hε0 hε1 hq0 hqρ.le ha.le (by rw [ha_def]; linarith)
    exact this
  -- the gain of the chosen windows
  have hqx : ρ * (1 - xm) ≤ q := by
    have h1 : (p + h) * (ρ - q) ≤ w * ρ ^ m := by
      have e : (p + h) * (ρ - q) = w * (1 - q) * q ^ m := by rw [hρ]; exact hqeq
      rw [e]
      have h3 : (1 - q) * q ^ m ≤ ρ ^ m := by
        calc (1 - q) * q ^ m ≤ 1 * q ^ m := mul_le_mul_of_nonneg_right (by linarith) hqm0.le
          _ ≤ ρ ^ m := by rw [one_mul]; exact hqm
      calc w * (1 - q) * q ^ m = w * ((1 - q) * q ^ m) := by ring
        _ ≤ w * ρ ^ m := mul_le_mul_of_nonneg_left h3 hw.le
    have h2 : ρ * xm * (p + h) = w * ρ ^ m := by
      show ρ * (w * ρ ^ m / p) * (p + h) = w * ρ ^ m
      have e : ρ * (w * ρ ^ m / p) * (p + h) = w * ρ ^ m * (ρ * (p + h)) / p := by ring
      rw [e, hρp]
      field_simp
    have h3 : (p + h) * (ρ - q) ≤ (p + h) * (ρ * xm) := by
      rw [show (p + h) * (ρ * xm) = ρ * xm * (p + h) by ring, h2]
      exact h1
    have h4 : ρ - q ≤ ρ * xm := le_of_mul_le_mul_left h3 (by linarith)
    have e2 : ρ * (1 - xm) = ρ - ρ * xm := by ring
    linarith
  have hxm1 : xm ≤ 1 := by
    have : xm ≤ (m : ℝ) * xm := le_mul_of_one_le_left (by rw [hxm]; positivity) hmr1
    linarith
  have hx0 : 0 ≤ xm := by rw [hxm]; positivity
  have hXb : q ^ m * Gm ≤ m * X' := by
    have e : (m : ℝ) * X' = (1 - ε) * q ^ m * (a ^ 2 * S c) := by
      rw [hX', Finset.mul_sum, hS]
      simp only
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [hbc]
      calc (m : ℝ) * ((ℓ : ℝ) * ((a * c ^ ℓ) * (b * v * q ^ (m - 1) * a)))
          = (ℓ : ℝ) * c ^ ℓ * a ^ 2 * (((m : ℝ) * ε * v) * (q * q ^ (m - 1))) := by
            rw [hb_def]; ring
        _ = (1 - ε) * q ^ m * (a ^ 2 * ((ℓ : ℝ) * c ^ ℓ)) := by rw [hmεv, hqq]; ring
    rw [e, hGm]
    have h1 : (1 - ρ) ^ 2 ≤ a ^ 2 := by
      apply pow_le_pow_left₀ (by linarith); rw [ha_def]; linarith
    have hy0 : 0 ≤ ρ * (1 - xm) * (1 - ε) := by
      apply mul_nonneg (mul_nonneg hρ0.le (by linarith)) (by linarith)
    have h2 : S (ρ * (1 - xm) * (1 - ε)) ≤ S c := by
      rw [hS]
      apply slb_S_mono K _ _ hy0
      rw [hc_def]
      exact mul_le_mul_of_nonneg_right hqx (by linarith)
    have h3 : 0 ≤ S (ρ * (1 - xm) * (1 - ε)) := slb_S_nonneg K _ hy0
    have h4 : (1 - ρ) ^ 2 * S (ρ * (1 - xm) * (1 - ε)) ≤ a ^ 2 * S c :=
      mul_le_mul h1 h2 h3 (by positivity)
    have h5 : 0 ≤ (1 - ε) * q ^ m := by
      apply mul_nonneg (by linarith) hqm0.le
    calc q ^ m * ((1 - ε) * (1 - ρ) ^ 2 * S (ρ * (1 - xm) * (1 - ε)))
        = (1 - ε) * q ^ m * ((1 - ρ) ^ 2 * S (ρ * (1 - xm) * (1 - ε))) := by ring
      _ ≤ (1 - ε) * q ^ m * (a ^ 2 * S c) := mul_le_mul_of_nonneg_left h4 h5
  -- ρ^m ≤ U1 q^m
  have hUb : ρ ^ m ≤ U1m * q ^ m := slb_U_real ρ q (xm) m hρ0.le hxm1 hmx1m hqx
  have hU0 : 0 ≤ U1m := by
    rw [hU1m]
    apply div_nonneg zero_le_one; linarith only [hmx1m]
  have hT0 : 0 ≤ Tm := by
    show 0 ≤ (1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * (Nat.sqrt m))
      + m * ρ ^ (Nat.sqrt m + 1)
    have h1 : 0 ≤ (1 - ε) / ε ^ 2 := div_nonneg (by linarith) (by positivity)
    exact add_nonneg (mul_nonneg h1 (Real.exp_pos _).le) (by positivity)
  have hδ'le : δ' ≤ 1 := le_trans hδ'1 (by norm_num)
  have hFGle : (1 - δ') * U1m * (h * ρ + w * ρ ^ m + w * Tm) / h + Tm ≤ Gm := hFGm.le
  have hfin := slb_final_real h w δ' ρ q L E' X' (U1m) (Tm) (Gm) m hm1 hh hw hδ'le
    hq0 hq1.le hρ0.le hLle hE0 hEb hXb hUb hT0 hU0 hFGle
  -- the costs
  have hCs0 : optCost (slb_mu a b c v) m h p w ≠ 0 := by
    have hnv := newsvendor_lower_bound (slb_mu a b c v) (slb_mu_Iio a b c v hv0.le)
      (slb_mu_integrable a b c v id) m hm1 h p w hh hp hw.le
    have hpos := slb_mis_pos a b c v h p ha hb hc hh hp (nvTarget (slb_mu a b c v) h p)
    intro h0
    rw [h0] at hnv
    have : ENNReal.ofReal (nvCost (slb_mu a b c v) h p) = 0 := nonpos_iff_eq_zero.1 hnv
    rw [ENNReal.ofReal_eq_zero] at this
    unfold nvCost at this
    exact absurd this (not_le.2 hpos)
  have hC1t : menuCost (slb_mu a b c v) m h p w 1 ≠ ⊤ := by
    obtain ⟨S0⟩ := demandEnv_nonempty (slb_mu a b c v)
    obtain ⟨W, -, hC⟩ := base_stock_average_cost (slb_mu a b c v) (slb_mu_Iio a b c v hv0.le)
      (slb_mu_integrable a b c v id) m hm1 h p w hh hp hw.le S0 1 zero_le_one
    have hle : menuCost (slb_mu a b c v) m h p w 1 ≤ avgCost S0 m h p w (fun _ _ => 1) := by
      unfold menuCost
      exact iInf_le_of_le S0 (iInf_le_of_le {1} (iInf_le_of_le (Finset.card_singleton 1).le
        (iInf_le_of_le ⟨fun _ _ => 1, fun _ => measurable_const⟩
          (iInf_le_of_le (fun _ _ => Finset.mem_singleton_self 1) le_rfl))))
    rw [hC] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hX0 : 0 ≤ X' := by
    have hbc0 : 0 ≤ b + c := by linarith only [hb, hc]
    exact Finset.sum_nonneg (fun ℓ _ => mul_nonneg (Nat.cast_nonneg ℓ)
      (mul_nonneg (mul_nonneg ha.le (pow_nonneg hc.le ℓ))
        (mul_nonneg (mul_nonneg (mul_nonneg hb.le hv0.le) (pow_nonneg hbc0 _)) ha.le)))
  clear_value L E' X'
  have hwE : 0 ≤ w * E' := mul_nonneg hw.le hE0
  have hwX : 0 ≤ w * X' := mul_nonneg hw.le hX0
  have hBpos : 0 < L + w * E' := add_pos_of_pos_of_nonneg hLpos hwE
  have hAnn : 0 ≤ L + w * X' := add_nonneg hLpos.le hwX
  have hineq : (1 - δ') * (w / (m * h) * ρ ^ m) * (L + w * E') ≤ L + w * X' - (L + w * E') := by
    have e : L + w * X' - (L + w * E') = w * X' - w * E' := by ring
    rw [e]; exact hfin
  have hgoal := slb_goal (menuCost (slb_mu a b c v) m h p w 1) (optCost (slb_mu a b c v) m h p w)
    (L + w * X') (L + w * E') ((1 - δ') * (w / (m * h) * ρ ^ m)) hBpos hAnn hlower hupper
    hCs0 hC1t hineq
  exact ⟨slb_mu a b c v, inferInstance, slb_mu_Iio a b c v hv0.le,
    slb_mu_integrable a b c v id, hCs0, hgoal⟩

theorem solution (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      Integrable id μ ∧ optCost μ m h p w ≠ 0 ∧
      (1 - δ) * (w / (m * h) * (p / (p + h)) ^ m)
        ≤ (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1 := by
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 2 := min_le_right _ _
  have hδδ' : δ' ≤ δ := min_le_left _ _
  set ρ := p / (p + h) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  have hρp : ρ * (p + h) = p := by rw [hρ]; field_simp
  obtain ⟨ε, hε0, hε1, K, hK⟩ := slb_choose_eps ρ δ' hρ0 hρ1 hδ'0
  set S : ℝ → ℝ := fun y => ∑ ℓ ∈ Finset.range K, (ℓ : ℝ) * y ^ ℓ with hS
  set T : ℕ → ℝ := fun m => (1 - ε) / ε ^ 2 * Real.exp (-(m * ε ^ 4) + ε * (Nat.sqrt m))
    + m * ρ ^ (Nat.sqrt m + 1) with hT
  set x : ℕ → ℝ := fun m => w * ρ ^ m / p with hx
  set U1 : ℕ → ℝ := fun m => 1 / (1 - m * x m) with hU1
  set G : ℕ → ℝ := fun m => (1 - ε) * (1 - ρ) ^ 2 * S (ρ * (1 - x m) * (1 - ε)) with hG
  set F : ℕ → ℝ := fun m => (1 - δ') * U1 m * (h * ρ + w * ρ ^ m + w * T m) / h + T m
    with hF
  have hρm : Tendsto (fun m : ℕ => ρ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
  have hTt : Tendsto T atTop (𝓝 0) := slb_tendsto_T ε ρ hε0 hρ0 hρ1
  have hxt : Tendsto x atTop (𝓝 0) := by
    have := (hρm.const_mul w).div_const p
    simpa [hx] using this
  have hmxt : Tendsto (fun m : ℕ => (m : ℝ) * x m) atTop (𝓝 0) := by
    have h1 := (tendsto_self_mul_const_pow_of_abs_lt_one
      (by rw [abs_of_pos hρ0]; exact hρ1)).const_mul (w / p)
    rw [mul_zero] at h1
    refine h1.congr (fun m => ?_)
    simp only [hx]
    ring
  have hU1t : Tendsto U1 atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 1 - (m : ℝ) * x m) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hmxt
    rw [sub_zero] at h1
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero
    rw [div_one] at h2
    exact h2
  have hSc : Continuous S := continuous_finsetSum _ (fun ℓ _ =>
    continuous_const.mul (continuous_pow ℓ))
  have hGt : Tendsto G atTop (𝓝 ((1 - ε) * (1 - ρ) ^ 2 * S (ρ * (1 - ε)))) := by
    have h1 : Tendsto (fun m : ℕ => ρ * (1 - x m) * (1 - ε)) atTop
        (𝓝 (ρ * (1 - 0) * (1 - ε))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hxt)).mul tendsto_const_nhds
    rw [sub_zero, mul_one] at h1
    exact tendsto_const_nhds.mul ((hSc.tendsto _).comp h1)
  have hFt : Tendsto F atTop (𝓝 ((1 - δ') * ρ)) := by
    have h1 : Tendsto (fun m : ℕ => h * ρ + w * ρ ^ m + w * T m) atTop
        (𝓝 (h * ρ + w * 0 + w * 0)) :=
      (tendsto_const_nhds.add (hρm.const_mul w)).add (hTt.const_mul w)
    have h2 := ((tendsto_const_nhds (x := 1 - δ')).mul hU1t).mul h1
    have h3 := (h2.div_const h).add hTt
    have hv : (1 - δ') * 1 * (h * ρ + w * 0 + w * 0) / h + 0 = (1 - δ') * ρ := by
      field_simp
      ring
    rw [hv] at h3
    exact h3
  have hFG : ∀ᶠ m in atTop, F m < G m := hFt.eventually_lt hGt hK
  have hmx1 : ∀ᶠ m : ℕ in atTop, (m : ℝ) * x m < 1 := hmxt.eventually_lt_const (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / ε)
  filter_upwards [hFG, hmx1, eventually_ge_atTop (N * N), eventually_ge_atTop K,
    eventually_ge_atTop 4] with m hFGm hmx1m hmN hmK hm4
  obtain ⟨μ, h1, h2, h3, h4, h5⟩ := slb_per_m h p w hh hp hw ρ hρ δ' ε hδ'1 hε0 hε1 K N m hN
    hmN hmK hm4 hmx1m hFGm
  refine ⟨μ, h1, h2, h3, h4, ?_⟩
  have hQ0 : 0 ≤ w / (m * h) * ρ ^ m := by positivity
  have hd : 1 - δ ≤ 1 - δ' := by linarith only [hδδ']
  have : (1 - δ) * (w / (m * h) * ρ ^ m) ≤ (1 - δ') * (w / (m * h) * ρ ^ m) :=
    mul_le_mul_of_nonneg_right hd hQ0
  exact le_trans this h5
