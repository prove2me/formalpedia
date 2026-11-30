-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_multiclass_measurable_suprema
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:40:24.698577+00:00
-- url     : https://prove2.me/submissions/6fb38438-f706-4d27-9e9d-259514372fe9

import Mathlib
import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Theorems.hex_a9.hex_c1.Thm_FoundationsML_MultiClass_margin_loss_rademacher_le_proj1
import Theorems.hex_78.hex_29.Thm_FoundationsML_MultiClass_slot_symmetrization_bound_measurable

open MeasureTheory FoundationsML.MultiClass

namespace Meas92

lemma mlf_mem (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) : MarginLossFunction ρ t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_rfl⟩
  · constructor
    · have : t / ρ ≤ 1 := (div_le_one hρ).2 h2
      linarith
    · have : 0 < t / ρ := div_pos (lt_of_not_ge h1) hρ
      linarith
  · exact ⟨le_rfl, by norm_num⟩

lemma mlf_lip (ρ : ℝ) (hρ : 0 < ρ) (s t : ℝ) :
    |MarginLossFunction ρ s - MarginLossFunction ρ t| ≤ (1 / ρ) * |s - t| := by
  -- Φρ = clamp(1 - x/ρ, 0, 1)
  have key : ∀ x, MarginLossFunction ρ x = max 0 (min 1 (1 - x / ρ)) := by
    intro x
    unfold MarginLossFunction
    split_ifs with h1 h2
    · have : x / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hρ.le
      rw [min_eq_left (by linarith)]
      simp
    · have h3 : x / ρ ≤ 1 := (div_le_one hρ).2 h2
      have h4 : 0 < x / ρ := div_pos (lt_of_not_ge h1) hρ
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · have h3 : 1 < x / ρ := (one_lt_div hρ).2 (lt_of_not_ge h2)
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [key, key]
  have h1 : |max 0 (min 1 (1 - s / ρ)) - max 0 (min 1 (1 - t / ρ))| ≤
      |(1 - s / ρ) - (1 - t / ρ)| := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := abs_min_sub_min_le_max (1:ℝ) (1 - s / ρ) 1 (1 - t / ρ)
    simpa using this
  calc _ ≤ |(1 - s / ρ) - (1 - t / ρ)| := h1
    _ = (1 / ρ) * |s - t| := by
      rw [show (1 - s / ρ) - (1 - t / ρ) = (t - s) / ρ by ring, abs_div, abs_of_pos hρ,
        abs_sub_comm]
      ring

lemma mlf_measurable (ρ : ℝ) (hρ : 0 < ρ) : Measurable (MarginLossFunction ρ) := by
  have : LipschitzWith (Real.toNNReal (1 / ρ)) (MarginLossFunction ρ) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact mlf_lip ρ hρ s t
  exact this.continuous.measurable

/-- sSup over a finite nonempty set of labels, compared for two score functions. -/
lemma sSup_image_sub_le {k : ℕ} (s : Set (Fin k)) (hs : s.Nonempty) (g g' : Fin k → ℝ) (d : ℝ)
    (h : ∀ y ∈ s, |g y - g' y| ≤ d) :
    |sSup (g '' s) - sSup (g' '' s)| ≤ d := by
  have hf : s.Finite := s.toFinite
  have hb : ∀ g : Fin k → ℝ, BddAbove (g '' s) := fun g => (hf.image g).bddAbove
  have hne : ∀ g : Fin k → ℝ, (g '' s).Nonempty := fun g => hs.image g
  have one : ∀ g g' : Fin k → ℝ, (∀ y ∈ s, |g y - g' y| ≤ d) →
      sSup (g '' s) ≤ sSup (g' '' s) + d := by
    intro g g' h
    refine csSup_le (hne g) ?_
    rintro _ ⟨y, hy, rfl⟩
    have := le_csSup (hb g') ⟨y, hy, rfl⟩
    have := (abs_le.1 (h y hy)).2
    linarith
  rw [abs_le]
  constructor
  · have := one g' g (fun y hy => by rw [abs_sub_comm]; exact h y hy)
    linarith
  · have := one g g' h
    linarith

lemma margin_sub_le {X : Type*} {k : ℕ} (hk : 2 ≤ k) (h h' : X × Fin k → ℝ) (x : X) (y : Fin k)
    (d : ℝ) (hd : ∀ y', |h (x, y') - h' (x, y')| ≤ d) :
    |MarginFunction h x y - MarginFunction h' x y| ≤ 2 * d := by
  unfold MarginFunction
  have hs : ({y' : Fin k | y' ≠ y} : Set (Fin k)).Nonempty := by
    by_cases hy : (y : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  have := sSup_image_sub_le {y' : Fin k | y' ≠ y} hs (fun y' => h (x, y')) (fun y' => h' (x, y')) d
    (fun y' _ => hd y')
  have h2 := hd y
  calc _ = |(h (x, y) - h' (x, y)) - (sSup ((fun y' => h (x, y')) '' {y' | y' ≠ y}) -
        sSup ((fun y' => h' (x, y')) '' {y' | y' ≠ y}))| := by ring_nf
    _ ≤ |h (x, y) - h' (x, y)| + |sSup ((fun y' => h (x, y')) '' {y' | y' ≠ y}) -
        sSup ((fun y' => h' (x, y')) '' {y' | y' ≠ y})| := abs_sub _ _
    _ ≤ 2 * d := by linarith

/-- measurability of `x ↦ ρ_h(x, f x)` from measurability of the sections. -/
lemma margin_measurable {X : Type*} [MeasurableSpace X] {k : ℕ} (g : X → Fin k → ℝ)
    (hg : ∀ y, Measurable fun x => g x y) (f : X → Fin k) (hf : Measurable f) :
    Measurable fun x => MarginFunction (fun q : X × Fin k => g q.1 q.2) x (f x) := by
  have hsec : ∀ y : Fin k, Measurable fun x =>
      MarginFunction (fun q : X × Fin k => g q.1 q.2) x y := by
    intro y
    unfold MarginFunction
    refine (hg y).sub ?_
    have : (fun x => sSup ((fun y' => g x y') '' {y' : Fin k | y' ≠ y})) =
        fun x => ⨆ y' : {y' : Fin k | y' ≠ y}, g x y' := by
      funext x; rw [sSup_image']
    simp only [this]
    exact Measurable.iSup fun y' => hg y'
  have hu : Measurable (Function.uncurry fun x y =>
      MarginFunction (fun q : X × Fin k => g q.1 q.2) x y) :=
    measurable_from_prod_countable_left (fun y => hsec y)
  exact hu.comp (measurable_id.prodMk hf)


lemma risk_le_integral {X : Type*} [MeasurableSpace X] {k : ℕ} (D : Measure X) [IsProbabilityMeasure D] (ρ : ℝ) (hρ : 0 < ρ)
    (f : X → Fin k) (h : X × Fin k → ℝ)
    (hmeas : Measurable fun x => MarginFunction h x (f x)) :
    GeneralizationError D f h ≤ ∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D := by
  unfold GeneralizationError
  have hs : MeasurableSet {x | MarginFunction h x (f x) ≤ 0} :=
    measurableSet_le hmeas measurable_const
  rw [show (D {x | MarginFunction h x (f x) ≤ 0}).toReal = D.real {x | MarginFunction h x (f x) ≤ 0}
    from rfl, ← integral_indicator_one hs]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hs)
  · exact Integrable.of_mem_Icc 0 1 ((mlf_measurable ρ hρ).comp hmeas).aemeasurable
      (ae_of_all _ fun x => mlf_mem ρ hρ _)
  · intro x
    by_cases hx : x ∈ {x | MarginFunction h x (f x) ≤ 0}
    · rw [Set.indicator_of_mem hx]
      have hx' : MarginFunction h x (f x) ≤ 0 := hx
      simp [MarginLossFunction, hx']
    · rw [Set.indicator_of_notMem hx]
      exact (mlf_mem ρ hρ _).1


lemma sgn_sum_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have h : ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) =
      ∑ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) :=
    (Fintype.sum_bijective (fun σ j => !σ j)
      (Function.Involutive.bijective fun σ => funext fun j => Bool.not_not _) _ _
      fun _ => rfl).symm
  have h2 : ∀ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) =
      -(if σ i then (1 : ℝ) else -1) := by
    intro σ; cases hσ : σ i <;> simp [hσ]
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

/-- the empirical Rademacher average of a nonempty bounded family is nonnegative -/
lemma rad_avg_nonneg {P : Type*} {m : ℕ} (Θ : Set P) (hne : Θ.Nonempty) (a : P → Fin m → ℝ)
    (C : ℝ) (hC : ∀ p ∈ Θ, ∀ i, |a p i| ≤ C) :
    0 ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
  obtain ⟨p0, hp0⟩ := hne
  apply mul_nonneg (by positivity)
  have hbdd : ∀ σ : Fin m → Bool, BddAbove ((fun p => (1 / (m : ℝ)) *
      ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
    intro σ
    refine ⟨(1 / (m : ℝ)) * ∑ _i : Fin m, C, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have := hC p hp i
    split_ifs
    · linarith [le_abs_self (a p i)]
    · linarith [neg_abs_le (a p i)]
  calc (0 : ℝ) = ∑ σ : Fin m → Bool, (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * a p0 i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.sum_mul, sgn_sum_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => le_csSup (hbdd σ) ⟨p0, hp0, rfl⟩

lemma avg_abs_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) (M : ℝ) (h : ∀ i, |c i| ≤ M) :
    |(1 / (m : ℝ)) * ∑ i, c i| ≤ M := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  calc 1 / (m : ℝ) * |∑ i, c i| ≤ 1 / (m : ℝ) * ∑ _i : Fin m, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

lemma erc_abs_le {Z : Type*} {m : ℕ} (hm : 0 < m) (G : Set (Z → ℝ)) (hne : G.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hM : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    |EmpiricalRademacherComplexity G S| ≤ M := by
  obtain ⟨g0, hg0⟩ := hne
  have hF : ∀ σ : Fin m → Bool, ∀ g ∈ G,
      |(1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)| ≤ M := by
    intro σ g hg
    apply avg_abs_le hm
    intro i
    rw [abs_mul]
    have : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [this, one_mul]; exact hM g hg i
  have hsup : ∀ σ : Fin m → Bool, |sSup ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)| ≤ M := by
    intro σ
    have hbdd : BddAbove ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) :=
      ⟨M, by rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg)⟩
    rw [abs_le]; constructor
    · exact le_trans (by linarith [(abs_le.1 (hF σ g0 hg0)).1]) (le_csSup hbdd ⟨g0, hg0, rfl⟩)
    · exact csSup_le ⟨_, g0, hg0, rfl⟩ (by
        rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg))
  unfold EmpiricalRademacherComplexity
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ m)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hsup (fun _ => true))
  calc 1 / (2 : ℝ) ^ m * |∑ σ : Fin m → Bool, _| ≤ 1 / (2 : ℝ) ^ m * ∑ _σ : Fin m → Bool, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hsup σ)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp

end Meas92

open Meas92 in
theorem solution
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ y : Fin k, Measurable (fun x => h (x, y)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Proj1 H) S))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hΦ : Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D) - EmpiricalMarginLoss ρ S f h) '' H)))
    (hghost : Measurable (fun Z : (Fin m → X) × (Fin m → X) => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (MarginLossFunction ρ (MarginFunction h (Z.2 i) (f (Z.2 i))) -
        MarginLossFunction ρ (MarginFunction h (Z.1 i) (f (Z.1 i))))) '' H)))
    (hrad : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        MarginLossFunction ρ (MarginFunction h (S i) (f (S i)))) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  classical
  rcases H.eq_empty_or_nonempty with hHe | hHne
  · have : {S : Fin m → X | ∀ h ∈ H, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))} = Set.univ := by
      ext S; simp [hHe]
    rw [this, measure_univ]; simp; linarith
  obtain ⟨M, hM⟩ := hHb
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  let L : (X × Fin k → ℝ) → X → ℝ := fun h x =>
    if h ∈ H then MarginLossFunction ρ (MarginFunction h x (f x)) else 0
  have hLH : ∀ h ∈ H, ∀ x, L h x = MarginLossFunction ρ (MarginFunction h x (f x)) :=
    fun h hh x => if_pos hh
  have hLb : ∀ h x, L h x ∈ Set.Icc (0 : ℝ) 1 := by
    intro h x
    by_cases hh : h ∈ H
    · rw [hLH h hh]; exact mlf_mem ρ hρ _
    · simp only [L, hh, if_false]; exact ⟨le_rfl, zero_le_one⟩
  have hmarg : ∀ h ∈ H, Measurable fun x => MarginFunction h x (f x) := fun h hh =>
    margin_measurable (fun x y => h (x, y)) (hHmeas h hh) f hf
  have hLm : ∀ h, Measurable (L h) := by
    intro h
    by_cases hh : h ∈ H
    · have : L h = fun x => MarginLossFunction ρ (MarginFunction h x (f x)) := funext (hLH h hh)
      rw [this]; exact (mlf_measurable ρ hρ).comp (hmarg h hh)
    · have : L h = fun _ => 0 := funext fun x => if_neg hh
      rw [this]; exact measurable_const
  have hLint : ∀ h, Integrable (L h) D := fun h =>
    Integrable.of_mem_Icc 0 1 (hLm h).aemeasurable (ae_of_all _ (hLb h))
  let ℓ : (X × Fin k → ℝ) → Fin m ⊕ Fin m → X → ℝ := fun h _ x => L h x
  let e : (X × Fin k → ℝ) → ℝ := fun h => ∫ x, L h x ∂D
  -- measurability of the suprema (book, footnote 3 p. 30)
  have himg : ∀ (F G : (X × Fin k → ℝ) → ℝ), (∀ h ∈ H, F h = G h) → F '' H = G '' H :=
    fun F G hFG => Set.image_congr hFG
  have hdevm : Measurable (fun S : Fin m → X =>
      sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' H)) := by
    have : (fun S : Fin m → X =>
        sSup ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' H)) =
        (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
          (∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D) - EmpiricalMarginLoss ρ S f h) '' H)) := by
      funext S
      congr 1
      refine himg _ _ fun h hh => ?_
      simp only [e, ℓ, EmpiricalMarginLoss, hLH h hh]
    rw [this]; exact hΦ
  have hJ : Measurable (fun Z : (Fin m → X) × (Fin m → X) =>
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (ℓ p (Sum.inr i) (Z.2 i) - ℓ p (Sum.inl i) (Z.1 i))) '' H)) := by
    have : (fun Z : (Fin m → X) × (Fin m → X) =>
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (ℓ p (Sum.inr i) (Z.2 i) - ℓ p (Sum.inl i) (Z.1 i))) '' H)) =
        (fun Z : (Fin m → X) × (Fin m → X) => sSup ((fun h : X × Fin k → ℝ =>
          (1 / (m : ℝ)) * ∑ i, (MarginLossFunction ρ (MarginFunction h (Z.2 i) (f (Z.2 i))) -
            MarginLossFunction ρ (MarginFunction h (Z.1 i) (f (Z.1 i))))) '' H)) := by
      funext Z
      congr 1
      refine himg _ _ fun h hh => ?_
      simp only [ℓ, hLH h hh]
    rw [this]; exact hghost
  have hside : ∀ (sd : Fin m → Fin m ⊕ Fin m) (σ : Fin m → Bool),
      Measurable (fun S : Fin m → X => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' H)) := by
    intro sd σ
    have : (fun S : Fin m → X => sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * ℓ p (sd i) (S i)) '' H)) =
        (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
          (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
            MarginLossFunction ρ (MarginFunction h (S i) (f (S i)))) '' H)) := by
      funext S
      congr 1
      refine himg _ _ fun h hh => ?_
      simp only [ℓ, hLH h hh]
    rw [this]; exact hrad σ
  -- the Rademacher bound
  set B : ℝ := (2 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m with hBdef
  have hP1ne : (Proj1 H).Nonempty := by
    obtain ⟨h, hh⟩ := hHne
    exact ⟨_, h, hh, ⟨0, by omega⟩, rfl⟩
  have hM0 : 0 ≤ M := by
    obtain ⟨h, hh⟩ := hHne
    obtain ⟨x⟩ : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      have : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
      have h1 := measure_univ (μ := D)
      rw [this, measure_empty] at h1
      exact zero_ne_one h1
    exact (abs_nonneg _).trans (hM h hh (x, ⟨0, by omega⟩))
  have hB : ∫ S, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * L p (S i)) '' H) ∂μ ≤ B := by
    have hpt : ∀ S : Fin m → X, (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (if σ i then (1 : ℝ) else -1) * L p (S i)) '' H) ≤
        (2 * (k : ℝ) / ρ) * EmpiricalRademacherComplexity (Proj1 H) S := by
      intro S
      refine le_trans (le_of_eq ?_) (margin_loss_rademacher_le_proj1 k hk H ⟨M, hM⟩ f ρ hρ m S)
      unfold EmpiricalRademacherComplexity
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
        simp only [hLH p hp]
      · rintro ⟨g, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨p, hp, ?_⟩
        simp only [hLH p hp]
    have hint : Integrable (fun S : Fin m → X =>
        (2 * (k : ℝ) / ρ) * EmpiricalRademacherComplexity (Proj1 H) S) μ := by
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound hHsup.aestronglyMeasurable M (ae_of_all _ fun S => ?_)
      rw [Real.norm_eq_abs]
      refine erc_abs_le hm _ hP1ne S M ?_
      rintro g ⟨h, hh, y, rfl⟩ i
      exact hM h hh _
    have hnn : ∀ S : Fin m → X, 0 ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        sSup ((fun p => (1 / (m : ℝ)) *
          ∑ i, (if σ i then (1 : ℝ) else -1) * L p (S i)) '' H) := fun S =>
      rad_avg_nonneg H hHne (fun p i => L p (S i)) 1 fun p _ i => by
        rw [abs_le]; constructor <;> linarith [(hLb p (S i)).1, (hLb p (S i)).2]
    calc _ ≤ ∫ S, (2 * (k : ℝ) / ρ) * EmpiricalRademacherComplexity (Proj1 H) S ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ hnn) hint (ae_of_all _ hpt)
      _ = B := by rw [integral_const_mul]; rfl
  have hprob := slot_symmetrization_bound_measurable D m hm H hHne ℓ e
    (fun p s x => hLb p x) (fun p s => hLm p)
    (fun p hp => ⟨p, hp, fun i => rfl, fun i => le_rfl⟩)
    (fun τ p hp => ⟨p, hp, fun i => ⟨rfl, rfl⟩⟩)
    B hB hB hdevm hJ (hside Sum.inl) (hside Sum.inr) δ hδ hδ1
  refine hprob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh
  simp only [Set.mem_setOf_eq] at hS
  have hrisk := risk_le_integral D ρ hρ f h (hmarg h hh)
  have he : ∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D = e h := by
    show _ = ∫ x, L h x ∂D
    exact integral_congr_ae (ae_of_all _ fun x => (hLH h hh x).symm)
  have hemp : EmpiricalMarginLoss ρ S f h = (1 / (m : ℝ)) * ∑ i, ℓ h (Sum.inl i) (S i) := by
    unfold EmpiricalMarginLoss
    simp only [ℓ, hLH h hh]
  have hbdd : BddAbove ((fun p => e p - (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i)) '' H) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    have he1 : e p ≤ 1 := by
      show ∫ x, L p x ∂D ≤ 1
      calc ∫ x, L p x ∂D ≤ ∫ _x, (1 : ℝ) ∂D :=
            integral_mono (hLint p) (integrable_const _) fun x => (hLb p x).2
        _ = 1 := by simp
    have hs0 : 0 ≤ (1 / (m : ℝ)) * ∑ i, ℓ p (Sum.inl i) (S i) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hLb p _).1)
    linarith
  have hle := le_csSup hbdd ⟨h, hh, rfl⟩
  have h2B : 2 * B = (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 H) m := by
    rw [hBdef]; ring
  rw [hemp]
  rw [he] at hrisk
  linarith
