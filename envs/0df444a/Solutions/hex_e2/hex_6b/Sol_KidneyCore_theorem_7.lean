-- Prove2me | solution 1 for KidneyCore.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:17:39.481825+00:00
-- url     : https://prove2.me/submissions/94d3476b-b29b-4d82-a6af-576795796bbc

import Theorems.hex_9c.hex_31.Thm_KidneyCore_lemma_2
import Theorems.hex_94.hex_24.Thm_KidneyCore_theorem_7_rounding
import Theorems.hex_d3.hex_f1.Thm_KidneyCore_core_of_rounding
import Theorems.hex_ee.hex_51.Thm_KidneyCore_paretoCore_of_core
import Theorems.hex_b4.hex_6f.Thm_KidneyCore_supplementedCore_card

open KidneyCore MeasureTheory

theorem KidneyCoreAux.glue {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) (hμ : μ Set.univ = 1) (d : Ω → ℕ) (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (t : ENNReal) (ht : t ≠ ⊤) (hmt : (m : ℝ) * t.toReal ≤ 1)
    (G : Set Ω) (hG : μ G ≥ 1 - t)
    (hgood : ∀ ω ∈ G, (d ω : ℝ) ≤ B) (hall : ∀ ω, d ω ≤ m) :
    (∫ ω, (d ω : ℝ) ∂μ) ≤ B + 1 ∧ μ {ω | (d ω : ℝ) ≤ B} ≥ 1 - t := by
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have hGm : MeasurableSet G := (Set.toFinite G).measurableSet
  have hcompl : μ Gᶜ ≤ t := by
    rw [prob_compl_eq_one_sub hGm]
    exact tsub_le_iff_right.2 (by rw [add_comm]; exact tsub_le_iff_right.1 hG)
  refine ⟨?_, le_trans hG (measure_mono fun ω hω => hgood ω hω)⟩
  let f : Ω → ℝ := fun ω => B + (m : ℝ) * Gᶜ.indicator (fun _ => (1 : ℝ)) ω
  have hpt : ∀ ω, (d ω : ℝ) ≤ f ω := by
    intro ω
    by_cases hω : ω ∈ G
    · have : ω ∉ Gᶜ := fun h => h hω
      simp only [f]; rw [Set.indicator_of_notMem this]; simpa using hgood ω hω
    · simp only [f]; rw [Set.indicator_of_mem (show ω ∈ Gᶜ from hω)]
      have := hall ω
      have : (d ω : ℝ) ≤ m := by exact_mod_cast this
      linarith
  have hint : ∫ ω, f ω ∂μ = B + (m : ℝ) * μ.real Gᶜ := by
    simp only [f]
    rw [integral_add (integrable_const _) (Integrable.of_finite), integral_const_mul,
      integral_indicator_const _ hGm.compl]
    simp
  calc (∫ ω, (d ω : ℝ) ∂μ) ≤ ∫ ω, f ω ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = B + (m : ℝ) * μ.real Gᶜ := hint
    _ ≤ B + (m : ℝ) * t.toReal := by
        gcongr
        exact ENNReal.toReal_mono ht hcompl
    _ ≤ B + 1 := by linarith

theorem KidneyCoreAux.wellFormed_economyAt {Org V Φ Ω : Type*} [MeasurableSpace Ω]
    (M : RandomCompatibilityModel Org V Φ Ω) (ω : Ω) : (M.economyAt ω).WellFormed := by
  refine ⟨M.altruists_have_donors, fun u v huv hv => M.deterministic_dummy_target u v huv hv ω,
    fun u v hu hv => ?_⟩
  by_cases huv : u = v
  · subst huv; exact M.no_self_arc ω u
  · exact M.dummy_donor_only_targets_dummy u v huv hu hv ω

theorem KidneyCoreAux.le_of_requirement {Org V : Type*} [Finite V] {E : Economy Org V} {d n : ℕ}
    (hd : IsDonorRequirement E d) (hn : HasSupplementedCoreAtMost E n) : d ≤ n := by
  by_contra h
  exact hd.2 n (by omega) hn

theorem KidneyCoreAux.tail4_ne_top (m : ℕ) : fourthPowerTail m ≠ ⊤ := by
  unfold fourthPowerTail
  apply ENNReal.pow_ne_top
  apply ENNReal.inv_ne_top.2
  exact (by positivity : (m + 2 : ENNReal) ≠ 0)

theorem KidneyCoreAux.tail4_mul_le (m : ℕ) : (m : ℝ) * (fourthPowerTail m).toReal ≤ 1 := by
  unfold fourthPowerTail
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
  have h1 : ((m + 2 : ENNReal)).toReal = (m : ℝ) + 2 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]; simp
  rw [h1]
  have hm : (0 : ℝ) ≤ m := by positivity
  have hpos : (0 : ℝ) < (m + 2) ^ 4 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_one hpos]
  nlinarith [sq_nonneg ((m : ℝ) + 2), sq_nonneg (m : ℝ)]

theorem KidneyCoreAux.one_le_two_log (m : ℕ) : (1 : ℝ) ≤ 2 * Real.log (m + 2 : ℝ) := by
  have h2 : Real.log 2 ≤ Real.log (m + 2 : ℝ) :=
    Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have := Real.log_two_gt_d9
  linarith

theorem solution :
    ∀ (g : ℕ) (p : ℝ) (Δ : ℕ), 0 < g → 0 < p → p ≤ 1 → 2 ≤ Δ →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω) (d : Ω → ℕ),
          M.HasParameters g p Δ →
          (∀ ω, IsDonorRequirement (M.economyAt ω) (d ω)) →
          Integrable (fun ω => (d ω : ℝ)) M.μ →
          (∫ ω, (d ω : ℝ) ∂M.μ) ≤ logarithmicBound C (Nat.card V) ∧
          M.μ {ω | (d ω : ℝ) ≤ logarithmicBound C (Nat.card V)} ≥
            1 - fourthPowerTail (Nat.card V) ∧
          (∀ ω, HasParetoSupplementedCoreAtMost (M.economyAt ω) (d ω)) := by
  intro g p Δ hg hp hp1 hΔ
  obtain ⟨C₀, hC₀, hlem⟩ := theorem_7_rounding g p Δ hg hp hp1 hΔ
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro Org V Φ Ω _ _ _ _ _ _ M d hpar hd hint
  set m := Nat.card V
  set G := {ω | ∀ y : FractionalExchange (M.economyAt ω).graph, y.IsFeasible →
            ∃ X : Exchange (M.economyAt ω).graph,
              (aggregateDeficit (M.economyAt ω) (y.utilityFloor (M.economyAt ω)) X : ℝ) ≤
                  logarithmicBound C₀ m}
  have hG : M.μ G ≥ 1 - fourthPowerTail m := hlem M hpar
  have hlogpos : 0 ≤ Real.log (m + 2 : ℝ) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have hB : 0 ≤ logarithmicBound C₀ m := by unfold logarithmicBound; positivity
  have hgood : ∀ ω ∈ G, (d ω : ℝ) ≤ logarithmicBound C₀ m := by
    intro ω hω
    obtain ⟨y, hy, hcore⟩ := lemma_2 (M.economyAt ω) (KidneyCoreAux.wellFormed_economyAt M ω)
    obtain ⟨X, hX⟩ := hω y hy
    have := KidneyCoreAux.le_of_requirement (hd ω)
      (core_of_rounding (M.economyAt ω) y hy hcore X _ le_rfl)
    exact le_trans (by exact_mod_cast this) hX
  have hall : ∀ ω, d ω ≤ m := fun ω =>
    KidneyCoreAux.le_of_requirement (hd ω) (supplementedCore_card (M.economyAt ω))
  obtain ⟨h1, h2⟩ := KidneyCoreAux.glue M.μ M.probability d m _ hB (fourthPowerTail m)
    (KidneyCoreAux.tail4_ne_top m) (KidneyCoreAux.tail4_mul_le m) G hG hgood hall
  have hmono : logarithmicBound C₀ m + 1 ≤ logarithmicBound (C₀ + 2) m := by
    unfold logarithmicBound
    have := KidneyCoreAux.one_le_two_log m
    nlinarith
  refine ⟨h1.trans hmono, le_trans h2 (measure_mono fun ω hω => ?_), fun ω =>
    paretoCore_of_core _ _ (hd ω).1⟩
  simp only [Set.mem_setOf_eq] at hω ⊢
  linarith
