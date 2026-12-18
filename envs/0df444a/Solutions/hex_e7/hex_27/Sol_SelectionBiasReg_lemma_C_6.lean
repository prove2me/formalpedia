-- Prove2me | solution 1 for SelectionBiasReg.lemma_C_6
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:09:14.920558+00:00
-- url     : https://prove2.me/submissions/e7c62b13-cabd-42ca-a556-025c77ce5bb6

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory SelectionBiasReg

private lemma c4S_ge {d : ℕ} {Xs : Set (Rd d)} {η : ℝ} (hη1 : η < 1) {f₀ : Xs → ℝ}
    {s : Xs → ℝ → ℝ} (hs : s ∈ c4S Xs η f₀) (x : Xs) (y : ℝ) : η ≤ s x y := by
  rcases hs with rfl | rfl
  · dsimp [constSelector, cMid]; linarith
  · dsimp [stepSelector]
    split_ifs <;> linarith

private lemma c4Q_nonneg {η : ℝ} (hη0 : 0 < η) {q : ℝ → ℝ} (hq : q ∈ c4Q η) (t : ℝ) : 0 ≤ q t := by
  have hc : 0 < cMid η := by dsimp [cMid]; linarith
  rcases hq with rfl | rfl
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
  · dsimp [stepDensity]
    apply add_nonneg
    · exact mul_nonneg (div_nonneg hη0.le hc.le) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
    · exact mul_nonneg (div_nonneg zero_le_one hc.le) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)

private lemma c4Q_eq_zero_of_not_mem {η : ℝ} {q : ℝ → ℝ} (hq : q ∈ c4Q η) {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) 1) : q t = 0 := by
  rcases hq with rfl | rfl
  · exact Set.indicator_of_notMem ht 1
  · have ht1 : t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h => ht ⟨h.1, by linarith [h.2]⟩
    have ht2 : t ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h => ht ⟨by linarith [h.1], h.2⟩
    rw [stepDensity, Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
    ring

private lemma c4Q_ge_on_Icc {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {q : ℝ → ℝ} (hq : q ∈ c4Q η)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : η / cMid η ≤ q t := by
  have hc : 0 < cMid η := by dsimp [cMid]; linarith
  have hc1 : cMid η < 1 := by dsimp [cMid]; linarith
  rcases hq with rfl | rfl
  · rw [unifDensity, Set.indicator_of_mem ht]
    rw [Pi.one_apply, div_le_one hc]
    dsimp [cMid]; linarith
  · dsimp [stepDensity]
    by_cases hhalf : t ≤ 1 / 2
    · have h1 : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1, hhalf⟩
      have h2 : t ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h => by linarith [h.1]
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
      simp
    · push Not at hhalf
      have h1 : t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h => by linarith [h.2]
      have h2 : t ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨hhalf, ht.2⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
      simp only [Pi.one_apply, mul_zero, mul_one, zero_add]
      exact div_le_div_of_nonneg_right hη1.le hc.le

private lemma c4Q_lintegral_Ioo {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {q : ℝ → ℝ} (hq : q ∈ c4Q η) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (q t) ∂volume = 1 := by
  have hc : 0 < cMid η := by dsimp [cMid]; linarith
  rcases hq with rfl | rfl
  · have h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (unifDensity t) = 1 := fun t ht => by
      rw [unifDensity, Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩)]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioo h_eq]
    simp [Real.volume_Ioo]
  · have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1 ∪ {1 / 2} := by
      ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]; constructor
      · rintro ⟨h0, h1⟩
        rcases lt_trichotomy t (1 / 2) with h | h | h
        · exact Or.inl (Or.inl ⟨h0, h⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨h, h1⟩)
      · rintro ((⟨h0, h⟩ | ⟨h, h1⟩) | rfl)
        · exact ⟨h0, by linarith⟩
        · exact ⟨by linarith, h1⟩
        · constructor <;> norm_num
    have hdisj1 : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ioo (1 / 2 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1]
    have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ioo (1 / 2 : ℝ) 1) {(1 / 2 : ℝ)} := by
      rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_singleton_iff] at h2
      rcases h1 with h | h <;> linarith [h.1, h.2]
    rw [hsplit, lintegral_union (measurableSet_singleton (1 / 2 : ℝ)) hdisj2,
        lintegral_union measurableSet_Ioo hdisj1]
    have h1 : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (stepDensity η t) = ENNReal.ofReal (η / cMid η) := fun t ht => by
      have ha : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.le⟩
      have hb : t ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h => by linarith [h.1, ht.2]
      rw [stepDensity, Set.indicator_of_mem ha, Set.indicator_of_notMem hb]
      norm_num
    have h2 : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal (stepDensity η t) = ENNReal.ofReal (1 / cMid η) := fun t ht => by
      have ha : t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h => by linarith [h.2, ht.1]
      have hb : t ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      rw [stepDensity, Set.indicator_of_notMem ha, Set.indicator_of_mem hb]
      norm_num
    rw [setLIntegral_congr_fun measurableSet_Ioo h1, setLIntegral_congr_fun measurableSet_Ioo h2]
    simp only [lintegral_singleton, Real.volume_singleton]
    norm_num
    rw [← ENNReal.ofReal_mul (div_nonneg hη0.le hc.le),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hη0.le hc.le) (by norm_num)) (by positivity)]
    have heq : η / cMid η * (1 / 2) + (cMid η)⁻¹ * (1 / 2) = 1 := by
      dsimp [cMid]; field_simp; ring
    rw [heq, ENNReal.ofReal_one]

private lemma inner_lower_le {d : ℕ} {Xs : Set (Rd d)} {η R B : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {f₀ : Xs → ℝ}
    {s s' : Xs → ℝ → ℝ} (hs : s ∈ c4S Xs η f₀) (hs' : s' ∈ c4S Xs η f₀)
    {q q' : ℝ → ℝ} (hq : q ∈ c4Q η) (hq' : q' ∈ c4Q η)
    (x : Xs) {a b : ℝ} (hab : a ≤ b) (hba_bd : b - a ≤ 2 * B * R) :
    ENNReal.ofReal (2 * η ^ 2 / (cMid η * max (2 * B * R) 1) * (b - a)) ≤
      ∫⁻ y, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume := by
  have hc : 0 < cMid η := by dsimp [cMid]; linarith
  have hc1 : cMid η < 1 := by dsimp [cMid]; linarith
  have hM : 1 ≤ max (2 * B * R) 1 := le_max_right _ _
  have hM0 : 0 < max (2 * B * R) 1 := lt_of_lt_of_le zero_lt_one hM
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · by_cases hgap : b - a < 1
    · -- Case 0 < b - a < 1: integrate over Ioo a b and Ioo (a+1) (b+1)
      let A := Set.Ioo a b
      let Bset := Set.Ioo (a + 1) (b + 1)
      have hdisj : Disjoint A Bset := by
        rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
      have h1 : ∀ y ∈ A, ENNReal.ofReal (η ^ 2 / cMid η) ≤
          ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| := by
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        have hyb : y - b ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1, hy.2]
        rw [c4Q_eq_zero_of_not_mem hq' hyb, mul_zero, sub_zero]
        have hya : y - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hsq := mul_le_mul (c4S_ge hη1 hs x y) (c4Q_ge_on_Icc hη0 hη1 hq hya)
          (div_nonneg hη0.le hc.le) (le_trans hη0.le (c4S_ge hη1 hs x y))
        rw [abs_of_nonneg (le_trans (by positivity) hsq),
            show η ^ 2 / cMid η = η * (η / cMid η) by ring]
        exact hsq
      have h2 : ∀ y ∈ Bset, ENNReal.ofReal (η ^ 2 / cMid η) ≤
          ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| := by
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        have hya : y - a ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2, hy.1]
        rw [c4Q_eq_zero_of_not_mem hq hya, mul_zero, zero_sub, abs_neg]
        have hyb : y - b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hsq := mul_le_mul (c4S_ge hη1 hs' x y) (c4Q_ge_on_Icc hη0 hη1 hq' hyb)
          (div_nonneg hη0.le hc.le) (le_trans hη0.le (c4S_ge hη1 hs' x y))
        rw [abs_of_nonneg (le_trans (by positivity) hsq),
            show η ^ 2 / cMid η = η * (η / cMid η) by ring]
        exact hsq
      have hI1 : ENNReal.ofReal (η ^ 2 / cMid η * (b - a)) ≤
          ∫⁻ y in A, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume := by
        calc ENNReal.ofReal (η ^ 2 / cMid η * (b - a))
            = ENNReal.ofReal (η ^ 2 / cMid η) * volume A := by
              rw [Real.volume_Ioo, ENNReal.ofReal_mul (div_nonneg (sq_nonneg η) hc.le)]
          _ = ∫⁻ _ in A, ENNReal.ofReal (η ^ 2 / cMid η) ∂volume := (setLIntegral_const A _).symm
          _ ≤ ∫⁻ y in A, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume :=
              setLIntegral_mono' measurableSet_Ioo h1
      have hI2 : ENNReal.ofReal (η ^ 2 / cMid η * (b - a)) ≤
          ∫⁻ y in Bset, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume := by
        calc ENNReal.ofReal (η ^ 2 / cMid η * (b - a))
            = ENNReal.ofReal (η ^ 2 / cMid η) * volume Bset := by
              rw [Real.volume_Ioo, show b + 1 - (a + 1) = b - a from by ring,
                  ENNReal.ofReal_mul (div_nonneg (sq_nonneg η) hc.le)]
          _ = ∫⁻ _ in Bset, ENNReal.ofReal (η ^ 2 / cMid η) ∂volume := (setLIntegral_const Bset _).symm
          _ ≤ ∫⁻ y in Bset, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume :=
              setLIntegral_mono' measurableSet_Ioo h2
      have h_union : ∫⁻ y in A ∪ Bset, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume ≤
          ∫⁻ y, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume :=
        setLIntegral_le_lintegral _ _
      rw [lintegral_union measurableSet_Ioo hdisj] at h_union
      calc ENNReal.ofReal (2 * η ^ 2 / (cMid η * max (2 * B * R) 1) * (b - a))
          ≤ ENNReal.ofReal (η ^ 2 / cMid η * (b - a) + η ^ 2 / cMid η * (b - a)) := by
            apply ENNReal.ofReal_le_ofReal
            have hle1 : 2 * η ^ 2 / (cMid η * max (2 * B * R) 1) * (b - a) ≤
                2 * η ^ 2 / cMid η * (b - a) := by
              apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab)
              apply div_le_div_of_nonneg_left (by positivity) hc
              exact le_mul_of_one_le_right hc.le hM
            have hsplit_eq : 2 * η ^ 2 / cMid η * (b - a) =
                η ^ 2 / cMid η * (b - a) + η ^ 2 / cMid η * (b - a) := by ring
            linarith
        _ = ENNReal.ofReal (η ^ 2 / cMid η * (b - a)) +
              ENNReal.ofReal (η ^ 2 / cMid η * (b - a)) :=
            ENNReal.ofReal_add (mul_nonneg (div_nonneg (sq_nonneg η) hc.le) (sub_nonneg.mpr hab))
              (mul_nonneg (div_nonneg (sq_nonneg η) hc.le) (sub_nonneg.mpr hab))
        _ ≤ _ := le_trans (add_le_add hI1 hI2) h_union
    · -- Case 1 ≤ b - a: integrate over Ioo a (a+1) and Ioo b (b+1)
      push Not at hgap
      let A := Set.Ioo a (a + 1)
      let Bset := Set.Ioo b (b + 1)
      have hdisj : Disjoint A Bset := by
        rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
      have h1 : ∀ y ∈ A, ENNReal.ofReal (η * q (y - a)) ≤
          ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| := by
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        have hyb : y - b ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.1, hy.2]
        rw [c4Q_eq_zero_of_not_mem hq' hyb, mul_zero, sub_zero]
        have hqnn := c4Q_nonneg hη0 hq (y - a)
        rw [abs_of_nonneg (mul_nonneg (le_trans hη0.le (c4S_ge hη1 hs x y)) hqnn)]
        exact mul_le_mul_of_nonneg_right (c4S_ge hη1 hs x y) hqnn
      have h2 : ∀ y ∈ Bset, ENNReal.ofReal (η * q' (y - b)) ≤
          ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| := by
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        have hya : y - a ∉ Set.Icc (0 : ℝ) 1 := fun h => by linarith [h.2, hy.1]
        rw [c4Q_eq_zero_of_not_mem hq hya, mul_zero, zero_sub, abs_neg]
        have hqnn := c4Q_nonneg hη0 hq' (y - b)
        rw [abs_of_nonneg (mul_nonneg (le_trans hη0.le (c4S_ge hη1 hs' x y)) hqnn)]
        exact mul_le_mul_of_nonneg_right (c4S_ge hη1 hs' x y) hqnn
      have hI1 : ENNReal.ofReal η ≤
          ∫⁻ y in A, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume := by
        have hshift : ∫⁻ y in A, ENNReal.ofReal (η * q (y - a)) ∂volume =
            ENNReal.ofReal η * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (q t) ∂volume := by
          have h_eq : ∀ y ∈ A, ENNReal.ofReal (η * q (y - a)) =
              ENNReal.ofReal η * ENNReal.ofReal (q (y - a)) := fun y _ => ENNReal.ofReal_mul hη0.le
          rw [setLIntegral_congr_fun measurableSet_Ioo h_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have him : Set.Ioo a (a + 1) = (fun y : ℝ => y - a) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
            ext y; simp only [Set.mem_Ioo, Set.mem_preimage]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, him]
          have hind : ∀ y, ((fun y => y - a) ⁻¹' Set.Ioo (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (q (y - a))) y =
              (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (q t)) (y - a) := by
            intro y; simp [Set.indicator_apply, sub_pos, sub_lt_iff_lt_add, add_comm]
          simp_rw [hind]
          exact lintegral_sub_right_eq_self _ a
        rw [c4Q_lintegral_Ioo hη0 hη1 hq, mul_one] at hshift
        rw [← hshift]
        exact setLIntegral_mono' measurableSet_Ioo h1
      have hI2 : ENNReal.ofReal η ≤
          ∫⁻ y in Bset, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume := by
        have hshift : ∫⁻ y in Bset, ENNReal.ofReal (η * q' (y - b)) ∂volume =
            ENNReal.ofReal η * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (q' t) ∂volume := by
          have h_eq : ∀ y ∈ Bset, ENNReal.ofReal (η * q' (y - b)) =
              ENNReal.ofReal η * ENNReal.ofReal (q' (y - b)) := fun y _ => ENNReal.ofReal_mul hη0.le
          rw [setLIntegral_congr_fun measurableSet_Ioo h_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have him : Set.Ioo b (b + 1) = (fun y : ℝ => y - b) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
            ext y; simp only [Set.mem_Ioo, Set.mem_preimage]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, him]
          have hind : ∀ y, ((fun y => y - b) ⁻¹' Set.Ioo (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (q' (y - b))) y =
              (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (q' t)) (y - b) := by
            intro y; simp [Set.indicator_apply, sub_pos, sub_lt_iff_lt_add, add_comm]
          simp_rw [hind]
          exact lintegral_sub_right_eq_self _ b
        rw [c4Q_lintegral_Ioo hη0 hη1 hq', mul_one] at hshift
        rw [← hshift]
        exact setLIntegral_mono' measurableSet_Ioo h2
      have h_union : ∫⁻ y in A ∪ Bset, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume ≤
          ∫⁻ y, ENNReal.ofReal |s x y * q (y - a) - s' x y * q' (y - b)| ∂volume :=
        setLIntegral_le_lintegral _ _
      rw [lintegral_union measurableSet_Ioo hdisj] at h_union
      calc ENNReal.ofReal (2 * η ^ 2 / (cMid η * max (2 * B * R) 1) * (b - a))
          ≤ ENNReal.ofReal (η + η) := by
            apply ENNReal.ofReal_le_ofReal
            have h1' : (b - a) / max (2 * B * R) 1 ≤ 1 :=
              (div_le_one hM0).mpr (le_trans hba_bd (le_max_left _ _))
            have h2' : η / cMid η ≤ 1 := (div_le_one hc).mpr (by dsimp [cMid]; linarith)
            have h3 : 2 * η ^ 2 / (cMid η * max (2 * B * R) 1) * (b - a) =
                2 * η * (η / cMid η) * ((b - a) / max (2 * B * R) 1) := by ring
            rw [h3]
            have h4 : 2 * η * (η / cMid η) * ((b - a) / max (2 * B * R) 1) ≤ 2 * η * 1 * 1 := by
              apply mul_le_mul
              · apply mul_le_mul_of_nonneg_left h2' (by positivity)
              · exact h1'
              · exact div_nonneg (sub_nonneg.mpr hab) hM0.le
              · positivity
            linarith
        _ = ENNReal.ofReal η + ENNReal.ofReal η := ENNReal.ofReal_add hη0.le hη0.le
        _ ≤ _ := le_trans (add_le_add hI1 hI2) h_union

theorem solution {d : ℕ} (Xs : Set (Rd d)) (η R B : ℝ) (f₀ : Xs → ℝ) (Dstar : Measure Xs)
    (hP : C4Params Xs η R B f₀ Dstar) :
    Condition2 (cartesian (c4F Xs B) (c4S Xs η f₀) {Dstar} (c4Q η)) (c4Rate η B R) := by
  have hη0 := hP.eta_pos
  have hη1 := hP.eta_lt_one
  have hR0 := hP.radius_nonneg
  have hB0 := hP.B_pos
  have hc : 0 < cMid η := by dsimp [cMid]; linarith
  have hM0 : 0 < max (2 * B * R) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : ℝ := 2 * η ^ 2 / (cMid η * max (2 * B * R) 1)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨?_, ?_⟩
  · intro ε hε
    dsimp [c4Rate]
    split_ifs
    · exact le_rfl
    · exact le_min (mul_nonneg hK0 hε) (by norm_num)
  · intro θ hθ θ' hθ' ε hε hsep
    rcases hθ with ⟨hf, hs, hD, hq⟩
    rcases hθ' with ⟨hf', hs', hD', hq'⟩
    rw [Set.mem_singleton_iff] at hD hD'
    by_cases hε0 : ε = 0
    · simp [hε0, c4Rate]
    · have hrate : c4Rate η B R ε ≤ K * ε := by
        dsimp [c4Rate]
        rw [if_neg hε0]
        exact min_le_left _ _
      have h_le1 : ENNReal.ofReal (c4Rate η B R ε) ≤ ENNReal.ofReal (K * ε) :=
        ENNReal.ofReal_le_ofReal hrate
      have h_le2 : ENNReal.ofReal (K * ε) ≤ ENNReal.ofReal K * l1Sep θ.D θ.f θ'.f := by
        rw [ENNReal.ofReal_mul hK0]
        gcongr
      have h_le3 : ENNReal.ofReal K * l1Sep θ.D θ.f θ'.f ≤
          discrepancy θ.D θ.f θ.s θ.q θ'.f θ'.s θ'.q := by
        dsimp [l1Sep, discrepancy]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_mul hK0]
        rcases hf with ⟨w, hw_norm, hw⟩
        rcases hf' with ⟨w', hw'_norm, hw'⟩
        have hfx : |θ.f x| ≤ B * R := by
          rw [hw x]
          calc |inner ℝ w (x : Rd d)| ≤ ‖w‖ * ‖(x : Rd d)‖ := abs_real_inner_le_norm w x
            _ ≤ B * R := mul_le_mul hw_norm (hP.norm_le x.1 x.2) (norm_nonneg _) hB0.le
        have hf'x : |θ'.f x| ≤ B * R := by
          rw [hw' x]
          calc |inner ℝ w' (x : Rd d)| ≤ ‖w'‖ * ‖(x : Rd d)‖ := abs_real_inner_le_norm w' x
            _ ≤ B * R := mul_le_mul hw'_norm (hP.norm_le x.1 x.2) (norm_nonneg _) hB0.le
        have hdiff_bd : |θ.f x - θ'.f x| ≤ 2 * B * R := by
          calc |θ.f x - θ'.f x| ≤ |θ.f x| + |θ'.f x| := abs_sub _ _
            _ ≤ B * R + B * R := add_le_add hfx hf'x
            _ = 2 * B * R := by ring
        dsimp only [obsKernel]
        rcases le_total (θ.f x) (θ'.f x) with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          exact inner_lower_le hη0 hη1 hs hs' hq hq' x hle (by rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdiff_bd)
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          have hsymm : ∀ y, |θ.s x y * θ.q (y - θ.f x) - θ'.s x y * θ'.q (y - θ'.f x)| =
              |θ'.s x y * θ'.q (y - θ'.f x) - θ.s x y * θ.q (y - θ.f x)| := fun y => abs_sub_comm _ _
          simp_rw [hsymm]
          exact inner_lower_le hη0 hη1 hs' hs hq' hq x hle (by
            rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff_bd)
      exact le_trans h_le1 (le_trans h_le2 (le_trans h_le3 le_add_self))
