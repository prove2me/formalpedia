-- Prove2me | solution 1 for SelectionBiasReg.proposition_5_13
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:31:45.866715+00:00
-- url     : https://prove2.me/submissions/74812237-c83b-4d24-ad51-d748c9b0a148

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model

open MeasureTheory ProbabilityTheory SelectionBiasReg

private lemma unifLaw_isProb : IsProbabilityMeasure unifLaw := by
  refine ⟨?_⟩
  rw [unifLaw, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

private lemma unifLaw_Iic {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    unifLaw (Set.Iic c) = ENNReal.ofReal c := by
  rw [unifLaw, Measure.restrict_apply measurableSet_Iic]
  have h1 : Set.Ioo (0 : ℝ) c ⊆ Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 := by
    intro u hu
    exact ⟨hu.2.le, hu.1, lt_of_lt_of_le hu.2 hc1⟩
  have h2 : Set.Iic c ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) c := by
    intro u hu
    exact ⟨hu.2.1.le, hu.1⟩
  refine le_antisymm ?_ ?_
  · calc volume (Set.Iic c ∩ Set.Ioo (0 : ℝ) 1)
        ≤ volume (Set.Icc (0 : ℝ) c) := measure_mono h2
      _ = ENNReal.ofReal c := by rw [Real.volume_Icc, sub_zero]
  · calc ENNReal.ofReal c
        = volume (Set.Ioo (0 : ℝ) c) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Set.Iic c ∩ Set.Ioo (0 : ℝ) 1) := measure_mono h1

open Classical in
private lemma measurable_if_some_none {α : Type*} [MeasurableSpace α]
    {p : α → Prop} (hp : MeasurableSet {ω | p ω})
    {g : α → ℝ} (hg : Measurable g) :
    Measurable (fun ω => if p ω then some (g ω) else none) := by
  intro B hB
  have hB₀ : MeasurableSet (some ⁻¹' B) := hB
  by_cases hnone : (none : Option ℝ) ∈ B
  · have hpre : (fun ω => if p ω then some (g ω) else none) ⁻¹' B =
        ({ω | p ω} ∩ g ⁻¹' (some ⁻¹' B)) ∪ {ω | p ω}ᶜ := by
      ext ω
      by_cases hω : p ω <;> simp [hω, hnone]
    rw [hpre]
    exact (hp.inter (hg hB₀)).union hp.compl
  · have hpre : (fun ω => if p ω then some (g ω) else none) ⁻¹' B =
        {ω | p ω} ∩ g ⁻¹' (some ⁻¹' B) := by
      ext ω
      by_cases hω : p ω <;> simp [hω, hnone]
    rw [hpre]
    exact hp.inter (hg hB₀)

private lemma auction_reduction_aux {Xsp Ω : Type*} [MeasurableSpace Xsp] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Xsp) (ξ : Ω → ℝ) (Dsel : Set Ω)
    (f : Xsp → ℝ) (hX : Measurable X) (hξ : Measurable ξ) (hD : MeasurableSet Dsel)
    (hf : Measurable f) (hind : IndepFun X ξ P) (s : Xsp → ℝ → ℝ) (hs : IsSelector s)
    (hv : IsCondProbVersion P Dsel (fun ω => (X ω, f (X ω) + ξ ω)) (fun v => s v.1 v.2)) :
    P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) = censoredLaw f s (P.map X) (P.map ξ) := by
  have : IsProbabilityMeasure unifLaw := unifLaw_isProb
  have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsProbabilityMeasure (P.map ξ) := Measure.isProbabilityMeasure_map hξ.aemeasurable
  let V : Ω → Xsp × ℝ := fun ω => (X ω, f (X ω) + ξ ω)
  have hV_meas : Measurable V := hX.prodMk ((hf.comp hX).add hξ)
  let ψ : Xsp × ℝ → Xsp × ℝ := fun p => (p.1, f p.1 + p.2)
  have hψ_meas : Measurable ψ := measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)
  have hV_law : P.map V = ((P.map X).prod (P.map ξ)).map ψ := by
    have hXZ := hind.map_prod_eq_prod_map_map hX.aemeasurable hξ.aemeasurable
    rw [← hXZ, Measure.map_map hψ_meas (hX.prodMk hξ)]
    rfl
  have hcensor_meas : Measurable (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) := by
    classical
    exact hX.prodMk (measurable_if_some_none hD ((hf.comp hX).add hξ))
  have hreveal_meas : Measurable (reveal f s) := by
    classical
    let gY : (Xsp × ℝ) × ℝ → ℝ := fun p => f p.1.1 + p.1.2
    have hgY : Measurable gY := (hf.comp measurable_fst.fst).add measurable_fst.snd
    have hE : MeasurableSet {p : (Xsp × ℝ) × ℝ | p.2 ≤ s p.1.1 (gY p)} :=
      measurableSet_le measurable_snd (hs.1.comp (measurable_fst.fst.prodMk hgY))
    exact measurable_fst.fst.prodMk (measurable_if_some_none hE hgY)
  have : IsProbabilityMeasure (P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω))) :=
    Measure.isProbabilityMeasure_map hcensor_meas.aemeasurable
  refine Measure.ext_prod fun {A} {B} hA hB => ?_
  have h_no_none : ∀ {B' : Set (Option ℝ)}, MeasurableSet B' → (none : Option ℝ) ∉ B' →
      P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) (A ×ˢ B') =
        censoredLaw f s (P.map X) (P.map ξ) (A ×ˢ B') := by
    intro B' hB' hnone
    have hB'₀ : MeasurableSet (some ⁻¹' B') := hB'
    have h_lhs : P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) (A ×ˢ B') =
        ∫⁻ v in A ×ˢ (some ⁻¹' B'), ENNReal.ofReal (s v.1 v.2) ∂(P.map V) := by
      rw [Measure.map_apply hcensor_meas (hA.prod hB')]
      have hpre : censorOn Dsel X (fun ω => f (X ω) + ξ ω) ⁻¹' (A ×ˢ B') =
          Dsel ∩ V ⁻¹' (A ×ˢ (some ⁻¹' B')) := by
        ext ω
        by_cases hω : ω ∈ Dsel <;> simp [censorOn, V, hω, hnone]
      rw [hpre]
      exact hv (A ×ˢ (some ⁻¹' B')) (hA.prod hB'₀)
    have h_rhs : censoredLaw f s (P.map X) (P.map ξ) (A ×ˢ B') =
        ∫⁻ v in A ×ˢ (some ⁻¹' B'), ENNReal.ofReal (s v.1 v.2) ∂(P.map V) := by
      rw [censoredLaw, Measure.map_apply hreveal_meas (hA.prod hB'),
        Measure.prod_apply ((hA.prod hB').preimage hreveal_meas)]
      have hslice : ∀ p : Xsp × ℝ,
          unifLaw (Prod.mk p ⁻¹' (reveal f s ⁻¹' (A ×ˢ B'))) =
            (A ×ˢ (some ⁻¹' B')).indicator (fun v => ENNReal.ofReal (s v.1 v.2)) (ψ p) := by
        intro p
        by_cases hp : ψ p ∈ A ×ˢ (some ⁻¹' B')
        · rw [Set.indicator_of_mem hp]
          have hset : Prod.mk p ⁻¹' (reveal f s ⁻¹' (A ×ˢ B')) = Set.Iic (s p.1 (f p.1 + p.2)) := by
            ext u
            simp only [Set.mem_preimage, Set.mem_prod, reveal, Set.mem_Iic] at hp ⊢
            by_cases hu : u ≤ s p.1 (f p.1 + p.2)
            · simp [hu, hp.1, hp.2, ψ]
            · simp [hu, hnone]
          rw [hset]
          exact unifLaw_Iic (hs.2 p.1 (f p.1 + p.2)).1 (hs.2 p.1 (f p.1 + p.2)).2
        · rw [Set.indicator_of_notMem hp]
          have hset : Prod.mk p ⁻¹' (reveal f s ⁻¹' (A ×ˢ B')) = ∅ := by
            ext u
            simp only [Set.mem_preimage, Set.mem_prod, reveal, Set.mem_empty_iff_false, iff_false] at hp ⊢
            by_cases hu : u ≤ s p.1 (f p.1 + p.2)
            · simp only [hu, ↓reduceIte, not_and]
              intro hA' hB''
              exact hp ⟨hA', hB''⟩
            · simp [hu, hnone]
          rw [hset, measure_empty]
      simp_rw [hslice]
      have hmeas_ind : Measurable ((A ×ˢ (some ⁻¹' B')).indicator fun v : Xsp × ℝ => ENNReal.ofReal (s v.1 v.2)) :=
        Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp hs.1) (hA.prod hB'₀)
      rw [← lintegral_indicator (hA.prod hB'₀), hV_law, lintegral_map hmeas_ind hψ_meas]
    rw [h_lhs, h_rhs]
  by_cases hnone : (none : Option ℝ) ∈ B
  · have h_none_meas : MeasurableSet ({none} : Set (Option ℝ)) := by
      change MeasurableSet (some ⁻¹' ({none} : Set (Option ℝ)))
      have : some ⁻¹' ({none} : Set (Option ℝ)) = ∅ := by ext; simp
      rw [this]
      exact MeasurableSet.empty
    have hB_diff_meas : MeasurableSet (B \ {none}) := hB.diff h_none_meas
    have h_range_meas : MeasurableSet (Set.range (some : ℝ → Option ℝ)) := by
      change MeasurableSet (some ⁻¹' Set.range (some : ℝ → Option ℝ))
      have : some ⁻¹' Set.range (some : ℝ → Option ℝ) = Set.univ := by ext; simp
      rw [this]
      exact MeasurableSet.univ
    have h_univ : P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) (A ×ˢ Set.univ) =
        censoredLaw f s (P.map X) (P.map ξ) (A ×ˢ Set.univ) := by
      rw [Measure.map_apply hcensor_meas (hA.prod MeasurableSet.univ),
        censoredLaw, Measure.map_apply hreveal_meas (hA.prod MeasurableSet.univ)]
      have h1 : censorOn Dsel X (fun ω => f (X ω) + ξ ω) ⁻¹' (A ×ˢ Set.univ) = X ⁻¹' A := by
        ext ω; simp [censorOn]
      have h2 : reveal f s ⁻¹' (A ×ˢ Set.univ) = (A ×ˢ Set.univ) ×ˢ Set.univ := by
        ext ⟨⟨x, e⟩, u⟩; simp [reveal]
      rw [h1, h2, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
      exact (Measure.map_apply hX hA).symm
    have h_range_eq : P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) (A ×ˢ Set.range some) =
        censoredLaw f s (P.map X) (P.map ξ) (A ×ˢ Set.range some) :=
      h_no_none h_range_meas (by simp)
    have h_none_eq : P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) (A ×ˢ {none}) =
        censoredLaw f s (P.map X) (P.map ξ) (A ×ˢ {none}) := by
      have h_split : A ×ˢ Set.univ = (A ×ˢ Set.range (some : ℝ → Option ℝ)) ∪ (A ×ˢ {none}) := by
        ext ⟨x, y⟩; cases y <;> simp
      have h_disj : Disjoint (A ×ˢ Set.range (some : ℝ → Option ℝ)) (A ×ˢ {none}) := by
        rw [Set.disjoint_left]
        rintro ⟨x, y⟩ ⟨_, y', rfl⟩ ⟨_, h2⟩
        simp at h2
      have hu1 := measure_union h_disj (hA.prod h_none_meas) (μ := P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)))
      have hu2 := measure_union h_disj (hA.prod h_none_meas) (μ := censoredLaw f s (P.map X) (P.map ξ))
      rw [← h_split] at hu1 hu2
      have hfin : P.map (censorOn Dsel X (fun ω => f (X ω) + ξ ω)) (A ×ˢ Set.range some) ≠ ⊤ :=
        measure_ne_top _ _
      exact (ENNReal.add_right_inj hfin).mp (by rw [← hu1, h_univ, hu2, h_range_eq])
    have hB_split : A ×ˢ B = (A ×ˢ (B \ {none})) ∪ (A ×ˢ {none}) := by
      ext ⟨x, y⟩
      simp only [Set.mem_prod, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, hy⟩; by_cases hyn : y = none <;> [right; left] <;> exact ⟨hx, by tauto⟩
      · rintro (⟨hx, hy, _⟩ | ⟨hx, rfl⟩) <;> exact ⟨hx, by assumption⟩
    have hB_disj : Disjoint (A ×ˢ (B \ {none})) (A ×ˢ {none}) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨_, _, hne⟩ ⟨_, rfl⟩
      exact hne rfl
    rw [hB_split, measure_union hB_disj (hA.prod h_none_meas),
      measure_union hB_disj (hA.prod h_none_meas),
      h_no_none hB_diff_meas (by simp), h_none_eq]
  · exact h_no_none hB hnone

theorem solution {Xsp Ω : Type*} [MeasurableSpace Xsp] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → Xsp) (ξ₁ ξ₀ : Ω → ℝ) (Dsel : Set Ω)
    (f₁ f₀ : Xsp → ℝ) (hX : Measurable X) (hξ₁ : Measurable ξ₁) (hξ₀ : Measurable ξ₀)
    (hD : MeasurableSet Dsel) (hf₁ : Measurable f₁) (hf₀ : Measurable f₀)
    (hind : IndepFun X (fun ω => (ξ₁ ω, ξ₀ ω)) P)
    (s₁ s₀ : Xsp → ℝ → ℝ) (hs₁ : IsSelector s₁) (hs₀ : IsSelector s₀)
    (hv₁ : IsCondProbVersion P Dsel (fun ω => (X ω, f₁ (X ω) + ξ₁ ω)) (fun v => s₁ v.1 v.2))
    (hv₀ : IsCondProbVersion P Dselᶜ (fun ω => (X ω, f₀ (X ω) + ξ₀ ω)) (fun v => s₀ v.1 v.2)) :
    P.map (censorOn Dsel X (fun ω => f₁ (X ω) + ξ₁ ω)) =
        censoredLaw f₁ s₁ (P.map X) (P.map ξ₁) ∧
      P.map (censorOn Dselᶜ X (fun ω => f₀ (X ω) + ξ₀ ω)) =
        censoredLaw f₀ s₀ (P.map X) (P.map ξ₀) :=
  ⟨auction_reduction_aux P X ξ₁ Dsel f₁ hX hξ₁ hD hf₁
      (hind.comp measurable_id measurable_fst) s₁ hs₁ hv₁,
    auction_reduction_aux P X ξ₀ Dselᶜ f₀ hX hξ₀ hD.compl hf₀
      (hind.comp measurable_id measurable_snd) s₀ hs₀ hv₀⟩
