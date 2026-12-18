-- Prove2me | solution 1 for SelectionBiasReg.theorem_C_4
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:43:33.947423+00:00
-- url     : https://prove2.me/submissions/bb6f187a-e155-4e23-a168-ed8993068e4c

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions
import Theorems.hex_25.hex_51.Thm_SelectionBiasReg_lemma_C_5
import Theorems.hex_e7.hex_27.Thm_SelectionBiasReg_lemma_C_6
import Theorems.hex_be.hex_86.Thm_SelectionBiasReg_lemma_C_8

open MeasureTheory ProbabilityTheory SelectionBiasReg

private lemma c4Q_isProbDensity {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {q : ℝ → ℝ} (hq : q ∈ c4Q η) :
    IsProbDensity q := by
  have hc : 0 < cMid η := by dsimp [cMid]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rcases hq with rfl | rfl
    · exact measurable_const.indicator measurableSet_Icc
    · exact (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).add
        (measurable_const.mul (measurable_const.indicator measurableSet_Ioc))
  · intro t
    rcases hq with rfl | rfl
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
    · dsimp [stepDensity]
      exact add_nonneg
        (mul_nonneg (div_nonneg hη0.le hc.le) (Set.indicator_nonneg (fun _ _ => zero_le_one) t))
        (mul_nonneg (div_nonneg zero_le_one hc.le) (Set.indicator_nonneg (fun _ _ => zero_le_one) t))
  · have h_out : ∀ t ∉ Set.Ioo (0 : ℝ) 1, (t = 0 ∨ t = 1) ∨ t ∉ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      by_cases hIcc : t ∈ Set.Icc (0 : ℝ) 1
      · left
        rcases eq_or_lt_of_le hIcc.1 with rfl | h0
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le hIcc.2 with rfl | h1
          · exact Or.inr rfl
          · exact absurd ⟨h0, h1⟩ ht
      · exact Or.inr hIcc
    have h_ae : (fun t => ENNReal.ofReal (q t)) =ᵐ[volume]
        (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (q t)) := by
      have h_null : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
        (Set.to_countable ({(0 : ℝ), 1} : Set ℝ)).measure_zero volume
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun t ht => ?_) h_null
      by_contra h01
      simp only [Set.mem_ofPred_eq] at ht
      by_cases hIoo : t ∈ Set.Ioo (0 : ℝ) 1
      · exact ht (by rw [Set.indicator_of_mem hIoo])
      · rcases h_out t hIoo with h | h
        · exact h01 h
        · have hq0 : q t = 0 := by
            rcases hq with rfl | rfl
            · exact Set.indicator_of_notMem h 1
            · have ht1 : t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h' => h ⟨h'.1, by linarith [h'.2]⟩
              have ht2 : t ∉ Set.Ioc (1 / 2 : ℝ) 1 := fun h' => h ⟨by linarith [h'.1], h'.2⟩
              rw [stepDensity, Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]; ring
          exact ht (by rw [Set.indicator_of_notMem hIoo, hq0, ENNReal.ofReal_zero])
    rw [lintegral_congr_ae h_ae, lintegral_indicator measurableSet_Ioo]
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
        rw [stepDensity, Set.indicator_of_mem ha, Set.indicator_of_notMem hb]; norm_num
      have h2 : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
          ENNReal.ofReal (stepDensity η t) = ENNReal.ofReal (1 / cMid η) := fun t ht => by
        have ha : t ∉ Set.Icc (0 : ℝ) (1 / 2) := fun h => by linarith [h.2, ht.1]
        have hb : t ∈ Set.Ioc (1 / 2 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
        rw [stepDensity, Set.indicator_of_notMem ha, Set.indicator_of_mem hb]; norm_num
      rw [setLIntegral_congr_fun measurableSet_Ioo h1, setLIntegral_congr_fun measurableSet_Ioo h2]
      simp only [lintegral_singleton, Real.volume_singleton]
      norm_num
      rw [← ENNReal.ofReal_mul (div_nonneg hη0.le hc.le),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg (div_nonneg hη0.le hc.le) (by norm_num)) (by positivity)]
      have heq : η / cMid η * (1 / 2) + (cMid η)⁻¹ * (1 / 2) = 1 := by
        dsimp [cMid]; field_simp; ring
      rw [heq, ENNReal.ofReal_one]

private lemma tvDist_self_eq_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    tvDist μ μ = 0 := by
  simp [tvDist]

theorem solution {d : ℕ} (Xs : Set (Rd d)) (hb : Bornology.IsBounded Xs) (hne : Xs.Nonempty) :
    ∃ (F : Set (Xs → ℝ)) (S : Set (Xs → ℝ → ℝ)) (D : Set (Measure Xs)) (Q : Set (ℝ → ℝ)),
      ClassesWF F S D Q ∧
      (∃ κ : ℝ, 0 < κ ∧ Condition2 (cartesian F S D Q) (fun ε => min (κ * ε) (1 / 2))) ∧
      ¬ SelectorIdentifiable F S D Q ∧
      (∀ ζ : ℝ, 0 < ζ → ∃ Fζ : Finset (Xs → ℝ), (↑Fζ : Set (Xs → ℝ)) ⊆ F ∧
        (∀ f ∈ F, ∃ g ∈ Fζ, ∀ x : Xs, |f x - g x| ≤ ζ) ∧
        (Fζ.card : ℝ) ≤ (1 + 1 / ζ) ^ (2 * d)) ∧
      S.ncard = 2 ∧ Q.ncard = 2 ∧
      (∀ (μ : Measure (Xs × ℝ)) (γ : ℝ), 0 ≤ γ → coverNum (l1DistSel μ) γ S ≤ 2) ∧
      (∀ γ : ℝ, 0 ≤ γ → coverNum tvDistQ γ Q ≤ 2) ∧
      D.ncard = 1 ∧ (∀ γ : ℝ, 0 ≤ γ → coverNum tvDistE γ D = 1) := by
  classical
  rcases hb.subset_closedBall (0 : Rd d) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right R₀ 1)
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hXs : ∀ x ∈ Xs, ‖x‖ ≤ R := fun x hx => by
    have hmem : x ∈ Metric.closedBall (0 : Rd d) R₀ := hR₀ hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact le_trans hmem (le_max_left R₀ 1)
  let B : ℝ := 1 / R
  have hB : 0 < B := div_pos zero_lt_one hRpos
  have hBR : B * R ≤ 1 := by simp [B, hRpos.ne']
  let η : ℝ := 1 / 2
  have hη0 : 0 < η := by norm_num
  have hη1 : η < 1 := by norm_num
  let x₀ : Xs := ⟨hne.some, hne.some_mem⟩
  let Dstar : Measure Xs := Measure.dirac x₀
  let f₀ : Xs → ℝ := fun _ => 0
  have hf₀ : f₀ ∈ c4F Xs B := ⟨0, by simp [hB.le], fun _ => by simp [f₀]⟩
  have hP : C4Params Xs η R B f₀ Dstar :=
    ⟨hη0, hη1, hR0, hXs, hB, hBR, hf₀, Measure.dirac.isProbabilityMeasure⟩
  refine ⟨c4F Xs B, c4S Xs η f₀, {Dstar}, c4Q η, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro f ⟨w, _, hw⟩
      have heq : f = fun x : Xs => inner ℝ w (x : Rd d) := funext hw
      rw [heq]
      exact (continuous_const.inner continuous_subtype_val).measurable
    · intro s hs
      rcases hs with rfl | rfl
      · refine ⟨measurable_const, fun _ _ => ⟨?_, ?_⟩⟩ <;> (dsimp [constSelector, cMid]; norm_num)
      · refine ⟨?_, fun x y => ?_⟩
        · have heq : Function.uncurry (stepSelector η f₀) =
              fun p : Xs × ℝ => if p.2 ≤ f₀ p.1 + 1 / 2 then η else if p.2 ≤ f₀ p.1 + 1 then 1 else η := rfl
          rw [heq]
          exact Measurable.ite (measurableSet_le measurable_snd (measurable_const.comp measurable_fst |>.add measurable_const))
            measurable_const
            (Measurable.ite (measurableSet_le measurable_snd (measurable_const.comp measurable_fst |>.add measurable_const))
              measurable_const measurable_const)
        · dsimp [stepSelector]; split_ifs <;> norm_num
    · rintro μ rfl
      exact Measure.dirac.isProbabilityMeasure
    · intro q hq
      exact c4Q_isProbDensity hη0 hη1 hq
  · let κ : ℝ := 2 * η ^ 2 / (cMid η * max (2 * B * R) 1)
    have hκ0 : 0 < κ := by
      have hc : 0 < cMid η := by dsimp [cMid]; linarith
      have hm : 0 < max (2 * B * R) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      positivity
    have hC2 := lemma_C_6 Xs η R B f₀ Dstar hP
    refine ⟨κ, hκ0, ?_⟩
    have h_rate_eq : ∀ ε : ℝ, 0 ≤ ε → c4Rate η B R ε = min (κ * ε) (1 / 2) := by
      intro ε hε
      dsimp [c4Rate, κ]
      split_ifs with h0
      · subst h0; simp
      · rfl
    refine ⟨fun ε hε => le_min (mul_nonneg hκ0.le hε) (by norm_num), ?_⟩
    intro θ hθ θ' hθ' ε hε hsep
    dsimp only
    rw [← h_rate_eq ε hε]
    exact hC2.2 θ hθ θ' hθ' ε hε hsep
  · exact (lemma_C_8 Xs η R B f₀ Dstar hP).2
  · intro ζ hζ
    rcases lemma_C_5 Xs R B hR0 hXs hB hBR ζ hζ with ⟨Fζ, hsub, hcov, hcard⟩
    refine ⟨Fζ, hsub, hcov, le_trans hcard ?_⟩
    have hbase : 1 + 2 * B * R / ζ ≤ (1 + 1 / ζ) ^ 2 := by
      have h1 : 2 * B * R / ζ ≤ 2 / ζ := by
        have : 2 * B * R ≤ 2 := by linarith
        exact div_le_div_of_nonneg_right this hζ.le
      have h2 : 0 ≤ (1 / ζ) ^ 2 := sq_nonneg _
      have hsq : (1 + 1 / ζ) ^ 2 = 1 + 2 / ζ + (1 / ζ) ^ 2 := by ring
      linarith
    have hbase_nn : 0 ≤ 1 + 2 * B * R / ζ := by positivity
    calc (1 + 2 * B * R / ζ) ^ d ≤ ((1 + 1 / ζ) ^ 2) ^ d := pow_le_pow_left₀ hbase_nn hbase d
      _ = (1 + 1 / ζ) ^ (2 * d) := by rw [← pow_mul]
  · have hne_S : (constSelector η : Xs → ℝ → ℝ) ≠ stepSelector η f₀ := by
      intro h
      have hpt := congrFun (congrFun h x₀) 0
      dsimp [constSelector, stepSelector, cMid, f₀, η] at hpt
      norm_num at hpt
    exact Set.ncard_pair hne_S
  · have hne_Q : (unifDensity : ℝ → ℝ) ≠ stepDensity η := by
      intro h
      have hpt := congrFun h 0
      have h1 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h2 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
      have h3 : (0 : ℝ) ∉ Set.Ioc (1 / 2 : ℝ) 1 := by simp
      simp only [unifDensity, stepDensity, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_notMem h3, Pi.one_apply, mul_one, mul_zero, add_zero, cMid, η] at hpt
      norm_num at hpt
    exact Set.ncard_pair hne_Q
  · intro μ γ hγ
    let C : Finset (Xs → ℝ → ℝ) := {constSelector η, stepSelector η f₀}
    have hcov : ∀ h ∈ c4S Xs η f₀, ∃ c ∈ C, l1DistSel μ h c ≤ ENNReal.ofReal γ := by
      intro h hh
      refine ⟨h, ?_, ?_⟩
      · rcases hh with rfl | rfl <;> simp [C]
      · simp [l1DistSel]
    calc coverNum (l1DistSel μ) γ (c4S Xs η f₀)
        ≤ (C.card : ℕ∞) := iInf₂_le C hcov
      _ ≤ 2 := by
          norm_cast
          exact Finset.card_le_two
  · intro γ hγ
    let C : Finset (ℝ → ℝ) := {unifDensity, stepDensity η}
    have hcov : ∀ h ∈ c4Q η, ∃ c ∈ C, tvDistQ h c ≤ ENNReal.ofReal γ := by
      intro h hh
      refine ⟨h, ?_, ?_⟩
      · rcases hh with rfl | rfl <;> simp [C]
      · simp [tvDistQ, tvDist_self_eq_zero]
    calc coverNum tvDistQ γ (c4Q η)
        ≤ (C.card : ℕ∞) := iInf₂_le C hcov
      _ ≤ 2 := by
          norm_cast
          exact Finset.card_le_two
  · simp
  · intro γ hγ
    apply le_antisymm
    · let C : Finset (Measure Xs) := {Dstar}
      have hcov : ∀ h ∈ ({Dstar} : Set (Measure Xs)), ∃ c ∈ C, tvDistE h c ≤ ENNReal.ofReal γ := by
        rintro h rfl
        refine ⟨Dstar, by simp [C], ?_⟩
        simp [tvDistE, tvDist_self_eq_zero]
      calc coverNum tvDistE γ ({Dstar} : Set (Measure Xs))
          ≤ (C.card : ℕ∞) := iInf₂_le C hcov
        _ = 1 := by simp [C]
    · refine le_iInf₂ fun C hcov => ?_
      rcases hcov Dstar rfl with ⟨c, hc, _⟩
      have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨c, hc⟩
      exact_mod_cast hpos
