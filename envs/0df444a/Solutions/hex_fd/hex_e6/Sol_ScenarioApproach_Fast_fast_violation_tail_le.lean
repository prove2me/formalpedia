-- Prove2me | solution 1 for ScenarioApproach.Fast.fast_violation_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:07:09.026418+00:00
-- url     : https://prove2.me/submissions/a855a771-aa59-4e11-a6b7-88f831779f23

import Mathlib
import Definitions.hex_8e.hex_38.Def_ScenarioApproach_Fast_scenarioProgram
import Definitions.hex_18.hex_f0.Def_ScenarioApproach_EmpiricalCosts_risk
import Definitions.hex_3d.hex_a9.Def_ScenarioApproach_Fast_fast
import Theorems.hex_e1.hex_30.Thm_ScenarioApproach_Fast_risk_tail_le_binomial_sum

open MeasureTheory

namespace FastMain

variable {Δ : Type*} [MeasurableSpace Δ]

theorem compl_bound (P : Measure Δ) [IsProbabilityMeasure P] {S T : Set Δ}
    (hT : MeasurableSet T) (hST : S ⊆ Tᶜ) {ε : ℝ} (hε : 0 ≤ ε)
    (hPT : ENNReal.ofReal ε ≤ P T) : P S ≤ ENNReal.ofReal (1 - ε) := by
  calc P S ≤ P Tᶜ := measure_mono hST
    _ = 1 - P T := prob_compl_eq_one_sub hT
    _ ≤ 1 - ENNReal.ofReal ε := tsub_le_tsub_left hPT 1
    _ = ENNReal.ofReal (1 - ε) := by rw [ENNReal.ofReal_sub _ hε, ENNReal.ofReal_one]

/-- If `X` is a real random variable and `g(c) = ℙ{X > c}`, then `ℙ{g(X) > ε} ≤ 1 - ε`. -/
theorem lowerset_prob_le (P : Measure Δ) [IsProbabilityMeasure P] (X : Δ → ℝ)
    (hX : Measurable X) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    P {δ | ε < (P {δ' | X δ < X δ'}).toReal} ≤ ENNReal.ofReal (1 - ε) := by
  classical
  set g : ℝ → ℝ := fun c => (P {δ' | c < X δ'}).toReal with hg
  have hmeasS : ∀ c, MeasurableSet {δ' | c < X δ'} := fun c => measurableSet_lt measurable_const hX
  have ganti : ∀ c c', c ≤ c' → g c' ≤ g c := fun c c' h =>
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun δ (hδ : c' < X δ) => (lt_of_le_of_lt h hδ : c < X δ))
  have hofReal : ∀ c, ε < g c → ENNReal.ofReal ε ≤ P {δ' | c < X δ'} := fun c h => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {δ' | c < X δ'})]
    exact ENNReal.ofReal_le_ofReal h.le
  show P {δ | ε < g (X δ)} ≤ _
  by_cases hall : ∀ c, ε < g c
  · have h0 : ENNReal.ofReal ε ≤ P (∅ : Set Δ) := by
      have hI : (⋂ k : ℕ, {δ' | (k : ℝ) < X δ'}) = ∅ := by
        ext δ
        simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_forall, not_lt]
        obtain ⟨k, hk⟩ := exists_nat_ge (X δ)
        exact ⟨k, hk⟩
      rw [← hI, Antitone.measure_iInter]
      · exact le_iInf fun k => hofReal _ (hall _)
      · intro i j hij δ (h : (j : ℝ) < X δ)
        exact (lt_of_le_of_lt (by exact_mod_cast hij) h : (i : ℝ) < X δ)
      · exact fun k => (hmeasS _).nullMeasurableSet
      · exact ⟨0, measure_ne_top _ _⟩
    exact compl_bound P MeasurableSet.empty (by simp) hε0 h0
  push_neg at hall
  obtain ⟨c0, hc0⟩ := hall
  by_cases hne : ∃ a, ε < g a
  swap
  · push_neg at hne
    have : {δ | ε < g (X δ)} = ∅ := by
      ext δ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hne (X δ)
    rw [this]; simp
  obtain ⟨a0, ha0⟩ := hne
  have hbdd : BddAbove {c | ε < g c} := ⟨c0, fun a (ha : ε < g a) => by
    by_contra h
    push_neg at h
    exact absurd (lt_of_lt_of_le ha (ganti _ _ h.le)) (not_lt.2 hc0)⟩
  set s := sSup {c | ε < g c} with hs_def
  have hle : ∀ a, ε < g a → a ≤ s := fun a ha => le_csSup hbdd ha
  by_cases hs : ε < g s
  · refine compl_bound P (hmeasS s) ?_ hε0 (hofReal s hs)
    intro δ (hδ : ε < g (X δ))
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
    exact hle _ hδ
  · have hT : MeasurableSet {δ' | s ≤ X δ'} := measurableSet_le measurable_const hX
    refine compl_bound P hT ?_ hε0 ?_
    · intro δ (hδ : ε < g (X δ))
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
      refine lt_of_le_of_ne (hle _ hδ) ?_
      rintro heq
      rw [heq] at hδ
      exact hs hδ
    · have hI : {δ' | s ≤ X δ'} = ⋂ k : ℕ, {δ' | s - 1 / ((k : ℝ) + 1) < X δ'} := by
        ext δ
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h k
          have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        · intro h
          by_contra hlt
          push_neg at hlt
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
          have := h k
          linarith
      rw [hI, Antitone.measure_iInter]
      · refine le_iInf fun k => hofReal _ ?_
        have hk : s - 1 / ((k : ℝ) + 1) < s := by
          have : 0 < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup ⟨a0, ha0⟩ hk
        exact lt_of_lt_of_le ha (ganti _ _ hlt.le)
      · intro i j hij δ (h : s - 1 / ((j : ℝ) + 1) < X δ)
        show s - 1 / ((i : ℝ) + 1) < X δ
        have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
          gcongr
        linarith
      · exact fun k => (measurableSet_lt measurable_const hX).nullMeasurableSet
      · exact ⟨0, measure_ne_top _ _⟩

theorem binSum_eq_one {n N : ℕ} (h : N < n + 1) (ε : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) = 1 := by
  have hsub : ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) =
      ∑ i ∈ Finset.range (n + 1), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro i hi hi'
    simp only [Finset.mem_range] at hi hi'
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [← hsub]
  have := (add_pow ε (1 - ε) N).symm
  rw [add_sub_cancel, one_pow] at this
  exact (Finset.sum_congr rfl fun i _ => by ring).trans this

end FastMain

open ScenarioApproach.Fast in
theorem solution
    {n N₁ N₂ : ℕ} [NeZero N₁] {Δ : Type*} [MeasurableSpace Δ]
    (P : MeasureTheory.Measure Δ) [MeasureTheory.IsProbabilityMeasure P]
    (ℓ : EuclideanSpace ℝ (Fin n) → Δ → ℝ)
    (hconv : ∀ δ, ConvexOn ℝ Set.univ (fun ν => ℓ ν δ))
    (hexu : ∀ (m : ℕ) [NeZero m] (ω : Fin m → Δ), ∃! ν, IsSolution ℓ ω ν)
    (hmeas : Measurable (Function.uncurry ℓ))
    (νstar : (Fin N₁ → Δ) → EuclideanSpace ℝ (Fin n))
    (hνstar : ∀ ω₁, IsSolution ℓ ω₁ (νstar ω₁)) (hνstar_meas : Measurable νstar)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    MeasureTheory.Measure.pi (fun _ : Fin (N₁ + N₂) => P)
        {ω | ε < ScenarioApproach.EmpiricalCosts.risk P ℓ (fastDecision νstar ω) (fastCost ℓ νstar ω)} ≤
      ENNReal.ofReal ((1 - ε) ^ N₂ *
        ∑ i ∈ Finset.range (n + 1), (N₁.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N₁ - i)) := by
  classical
  set B := ∑ i ∈ Finset.range (n + 1), (N₁.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N₁ - i) with hB
  set μ1 := Measure.pi (fun _ : Fin N₁ => P) with hμ1
  set μ2 := Measure.pi (fun _ : Fin N₂ => P) with hμ2
  set e : (Fin N₁ → Δ) × (Fin N₂ → Δ) ≃ᵐ (Fin (N₁ + N₂) → Δ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N₁ ⊕ Fin N₂ => Δ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => Δ) finSumFinEquiv) with he_def
  have he : MeasurePreserving e (μ1.prod μ2) (Measure.pi fun _ : Fin (N₁ + N₂) => P) :=
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin N₁ ⊕ Fin N₂ => P)).trans
      (measurePreserving_piCongrLeft (fun _ : Fin (N₁ + N₂) => P) finSumFinEquiv)
  have he1 : ∀ p j, e p (Fin.castAdd N₂ j) = p.1 j := by
    intro p j
    show (Equiv.piCongrLeft (fun _ => Δ) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin N₁ ⊕ Fin N₂ => Δ).symm p) _ = _
    rw [← finSumFinEquiv_apply_left j, Equiv.piCongrLeft_apply_apply]
    rfl
  have he2 : ∀ p j, e p (Fin.natAdd N₁ j) = p.2 j := by
    intro p j
    show (Equiv.piCongrLeft (fun _ => Δ) finSumFinEquiv)
      ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin N₁ ⊕ Fin N₂ => Δ).symm p) _ = _
    rw [← finSumFinEquiv_apply_right j, Equiv.piCongrLeft_apply_apply]
    rfl
  have hfirst : ∀ p, firstStage (e p) = p.1 := fun p => funext fun j => he1 p j
  set R : (Fin N₁ → Δ) → ℝ → ℝ := fun ω1 c => ScenarioApproach.EmpiricalCosts.risk P ℓ (νstar ω1) c
    with hR
  have hRmeas : Measurable (fun q : (Fin N₁ → Δ) × ℝ => R q.1 q.2) := by
    have hS : MeasurableSet {x : ((Fin N₁ → Δ) × ℝ) × Δ | x.1.2 < ℓ (νstar x.1.1) x.2} :=
      measurableSet_lt (measurable_snd.comp measurable_fst)
        (hmeas.comp ((hνstar_meas.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd))
    exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hS)
  have hcost : Measurable fun ω : Fin N₁ → Δ => scenarioCost ℓ ω (νstar ω) := by
    have : (fun ω : Fin N₁ → Δ => scenarioCost ℓ ω (νstar ω)) =
        Finset.univ.sup' Finset.univ_nonempty (fun i (ω : Fin N₁ → Δ) => ℓ (νstar ω) (ω i)) := by
      funext ω; simp [scenarioCost, Finset.sup'_apply]
    rw [this]
    exact Finset.measurable_sup' _ fun i _ =>
      hmeas.comp (hνstar_meas.prodMk (measurable_pi_apply i))
  set C1 : Set (Fin N₁ → Δ) := {ω | ε < ScenarioApproach.EmpiricalCosts.risk P ℓ (νstar ω)
    (scenarioCost ℓ ω (νstar ω))} with hC1_def
  have hC1 : MeasurableSet C1 :=
    measurableSet_lt measurable_const (hRmeas.comp (measurable_id.prodMk hcost))
  set F' : Set ((Fin N₁ → Δ) × (Fin N₂ → Δ)) :=
    {p | p.1 ∈ C1 ∧ ∀ j, ε < R p.1 (ℓ (νstar p.1) (p.2 j))} with hF'_def
  have hF' : MeasurableSet F' := by
    have : F' = Prod.fst ⁻¹' C1 ∩
        ⋂ j, {p : (Fin N₁ → Δ) × (Fin N₂ → Δ) | ε < R p.1 (ℓ (νstar p.1) (p.2 j))} := by
      ext p; simp [hF'_def]
    rw [this]
    refine (measurable_fst hC1).inter ?_
    refine MeasurableSet.iInter fun j => measurableSet_lt measurable_const ?_
    exact hRmeas.comp (measurable_fst.prodMk (hmeas.comp
      ((hνstar_meas.comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))))
  have hRanti : ∀ ω1 c c', c ≤ c' → R ω1 c' ≤ R ω1 c := fun ω1 c c' h =>
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun δ (hδ : c' < ℓ (νstar ω1) δ) => (lt_of_le_of_lt h hδ : c < ℓ (νstar ω1) δ))
  have hsub : e ⁻¹' {ω | ε < ScenarioApproach.EmpiricalCosts.risk P ℓ (fastDecision νstar ω)
      (fastCost ℓ νstar ω)} ⊆ F' := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_setOf_eq, fastDecision, hfirst] at hp
    have hp' : ε < R p.1 (fastCost ℓ νstar (e p)) := by
      simpa [hR, fastDecision, hfirst] using hp
    have hcostF : ∀ i, ℓ (νstar p.1) (e p i) ≤ fastCost ℓ νstar (e p) := by
      intro i
      simp only [fastCost, fastDecision, hfirst]
      exact Finset.le_sup' (fun i => ℓ (νstar p.1) (e p i)) (Finset.mem_univ i)
    refine ⟨?_, fun j => ?_⟩
    · show ε < R p.1 (scenarioCost ℓ p.1 (νstar p.1))
      refine lt_of_lt_of_le hp' (hRanti _ _ _ ?_)
      refine Finset.sup'_le _ _ fun j _ => ?_
      rw [← he1 p j]
      exact hcostF _
    · refine lt_of_lt_of_le hp' (hRanti _ _ _ ?_)
      rw [← he2 p j]
      exact hcostF _
  have hX : ∀ ω1 : Fin N₁ → Δ, Measurable (ℓ (νstar ω1)) := fun ω1 =>
    hmeas.comp (measurable_const.prodMk measurable_id)
  have hinner : ∀ ω1, μ2 (Prod.mk ω1 ⁻¹' F') ≤
      C1.indicator (fun _ => ENNReal.ofReal (1 - ε) ^ N₂) ω1 := by
    intro ω1
    by_cases h : ω1 ∈ C1
    · rw [Set.indicator_of_mem h]
      have : Prod.mk ω1 ⁻¹' F' =
          Set.pi Set.univ (fun _ : Fin N₂ => {δ | ε < R ω1 (ℓ (νstar ω1) δ)}) := by
        ext ω2; simp [hF'_def, h]
      rw [this, hμ2, Measure.pi_pi]
      calc ∏ j : Fin N₂, P {δ | ε < R ω1 (ℓ (νstar ω1) δ)}
          ≤ ∏ _j : Fin N₂, ENNReal.ofReal (1 - ε) :=
            Finset.prod_le_prod' fun j _ =>
              FastMain.lowerset_prob_le P (ℓ (νstar ω1)) (hX ω1) ε hε0 hε1
        _ = ENNReal.ofReal (1 - ε) ^ N₂ := by simp
    · rw [Set.indicator_of_notMem h]
      have : Prod.mk ω1 ⁻¹' F' = ∅ := by
        ext ω2; simp [hF'_def, h]
      rw [this, measure_empty]
  have hμC1 : μ1 C1 ≤ ENNReal.ofReal B := by
    by_cases hN : n + 1 ≤ N₁
    · exact ScenarioApproach.Fast.risk_tail_le_binomial_sum P ℓ hconv hexu hmeas νstar hνstar
        hνstar_meas hN ε hε0 hε1
    · rw [hB, FastMain.binSum_eq_one (by omega) ε, ENNReal.ofReal_one]
      exact prob_le_one
  rw [← he.map_eq, e.map_apply]
  calc (μ1.prod μ2) (e ⁻¹' _) ≤ (μ1.prod μ2) F' := measure_mono hsub
    _ = ∫⁻ ω1, μ2 (Prod.mk ω1 ⁻¹' F') ∂μ1 := Measure.prod_apply hF'
    _ ≤ ∫⁻ ω1, C1.indicator (fun _ => ENNReal.ofReal (1 - ε) ^ N₂) ω1 ∂μ1 :=
        lintegral_mono hinner
    _ = ENNReal.ofReal (1 - ε) ^ N₂ * μ1 C1 := lintegral_indicator_const hC1 _
    _ ≤ ENNReal.ofReal (1 - ε) ^ N₂ * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal ((1 - ε) ^ N₂ * B) := by
        rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_pow (by linarith)]
