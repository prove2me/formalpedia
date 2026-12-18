-- Prove2me | solution 1 for KidneyCore.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:18:55.608254+00:00
-- url     : https://prove2.me/submissions/39d40300-2024-43f8-b744-04f8c58d3b59

import Theorems.hex_9c.hex_31.Thm_KidneyCore_lemma_2
import Theorems.hex_a3.hex_da.Thm_KidneyCore_lemma_4
import Theorems.hex_61.hex_04.Thm_KidneyCore_pairwise_rounding
import Theorems.hex_d3.hex_f1.Thm_KidneyCore_core_of_rounding
import Theorems.hex_ee.hex_51.Thm_KidneyCore_paretoCore_of_core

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

/-- On a finite vertex set the independent odd-cycle number exists. -/
theorem KidneyCoreAux.exists_oddCycleNumber {V : Type*} [Fintype V] (G : CompatibilityGraph V) :
    ∃ ν, IsIndependentOddCycleNumber G ν := by
  classical
  have hbound : ∀ F : IndependentOddCycleFamily G, F.count ≤ Fintype.card V := by
    intro F
    have h0 : ∀ a : Fin F.count, 0 < (F.cycle a).length := fun a => by
      have := (F.cycle a).length_ge_three; omega
    let f : Fin F.count → V := fun a => (F.cycle a).vertex ⟨0, h0 a⟩
    have hf : Function.Injective f := by
      intro a b hab
      by_contra hne
      exact F.globally_disjoint a b _ _ hne hab
    simpa using Fintype.card_le_of_injective f hf
  let P : ℕ → Prop := fun n => ∃ F : IndependentOddCycleFamily G, F.count = n
  have hP0 : P 0 := ⟨⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩, rfl⟩
  refine ⟨Nat.findGreatest P (Fintype.card V),
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0, fun F => ?_⟩
  exact Nat.le_findGreatest (hbound F) ⟨F, rfl⟩


theorem KidneyCoreAux.tail3_ne_top (m : ℕ) : thirdPowerTail m ≠ ⊤ := by
  unfold thirdPowerTail
  apply ENNReal.pow_ne_top
  apply ENNReal.inv_ne_top.2
  exact (by positivity : (m + 2 : ENNReal) ≠ 0)

theorem KidneyCoreAux.tail3_mul_le (m : ℕ) : (m : ℝ) * (thirdPowerTail m).toReal ≤ 1 := by
  unfold thirdPowerTail
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
  have h1 : ((m + 2 : ENNReal)).toReal = (m : ℝ) + 2 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]; simp
  rw [h1]
  have hm : (0 : ℝ) ≤ m := by positivity
  have hpos : (0 : ℝ) < (m + 2) ^ 3 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_one hpos]
  nlinarith [sq_nonneg ((m : ℝ) + 2), sq_nonneg (m : ℝ)]

theorem KidneyCoreAux.oddCycleNumber_eq_zero_of_card_le {V : Type*} [Fintype V]
    {G : CompatibilityGraph V} (hV : Fintype.card V ≤ 2) {ν : ℕ}
    (hν : IsIndependentOddCycleNumber G ν) : ν = 0 := by
  obtain ⟨⟨F, rfl⟩, -⟩ := hν
  by_contra h
  have C := F.cycle ⟨0, by omega⟩
  have h3 := C.length_ge_three
  have := Fintype.card_le_of_injective C.vertex C.vertex_injective
  simp at this
  omega

theorem solution :
    ∀ (g : ℕ) (p : ℝ), 0 < g → 0 < p → p ≤ 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Org V Φ Ω : Type*} [Fintype Org] [Fintype V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω) (d : Ω → ℕ),
          M.HasParameters g p 2 →
          (∀ ω, IsDonorRequirement (M.economyAt ω) (d ω)) →
          Integrable (fun ω => (d ω : ℝ)) M.μ →
          (∫ ω, (d ω : ℝ) ∂M.μ) ≤ C * Real.log (Nat.card V : ℝ) ∧
          M.μ {ω | (d ω : ℝ) ≤ C * Real.log (Nat.card V : ℝ)} ≥
            1 - thirdPowerTail (Nat.card V) ∧
          (∀ ω, HasParetoSupplementedCoreAtMost (M.economyAt ω) (d ω)) := by
  intro g p hg hp hp1
  obtain ⟨C₁, hC₁, hlem⟩ := lemma_4 g p hg hp hp1
  refine ⟨2 * (C₁ + 2), by linarith, ?_⟩
  intro Org V Φ Ω _ _ _ _ _ _ M d hpar hd hint
  have hpareto : ∀ ω, HasParetoSupplementedCoreAtMost (M.economyAt ω) (d ω) := fun ω =>
    paretoCore_of_core _ _ (hd ω).1
  let ν : Ω → ℕ := fun ω => Classical.choose (KidneyCoreAux.exists_oddCycleNumber (M.economyAt ω).graph)
  have hν : ∀ ω, IsIndependentOddCycleNumber (M.economyAt ω).graph (ν ω) := fun ω =>
    Classical.choose_spec (KidneyCoreAux.exists_oddCycleNumber (M.economyAt ω).graph)
  have hdν : ∀ ω, d ω ≤ ν ω := by
    intro ω
    obtain ⟨y, hy, hcore⟩ := lemma_2 (M.economyAt ω) (KidneyCoreAux.wellFormed_economyAt M ω)
    obtain ⟨X, hX⟩ := pairwise_rounding (M.economyAt ω) hpar.2.1 y hy (ν ω) (hν ω)
    exact KidneyCoreAux.le_of_requirement (hd ω) (core_of_rounding (M.economyAt ω) y hy hcore X _ hX)
  set m := Nat.card V with hm
  by_cases hm2 : 2 ≤ m
  · have : IsProbabilityMeasure M.μ := ⟨M.probability⟩
    obtain ⟨hE, hP⟩ := hlem M ν hpar hν Integrable.of_finite
    set G := {ω | (ν ω : ℝ) ≤ logarithmicBound C₁ m}
    have hlogpos : 0 ≤ Real.log (m + 2 : ℝ) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    have hB : 0 ≤ logarithmicBound C₁ m := by unfold logarithmicBound; positivity
    have hgood : ∀ ω ∈ G, (d ω : ℝ) ≤ logarithmicBound C₁ m := fun ω hω =>
      le_trans (by exact_mod_cast hdν ω) hω
    have hall : ∀ ω, d ω ≤ m := by
      intro ω
      refine (hdν ω).trans ?_
      obtain ⟨⟨F, hF⟩, -⟩ := hν ω
      rw [← hF]
      have h0 : ∀ a : Fin F.count, 0 < (F.cycle a).length := fun a => by
        have := (F.cycle a).length_ge_three; omega
      have hf : Function.Injective (fun a : Fin F.count => (F.cycle a).vertex ⟨0, h0 a⟩) := by
        intro a b hab; by_contra hne; exact F.globally_disjoint a b _ _ hne hab
      have := Fintype.card_le_of_injective _ hf
      simp only [Fintype.card_fin] at this
      rw [hm, Nat.card_eq_fintype_card]; exact this
    obtain ⟨h1, h2⟩ := KidneyCoreAux.glue M.μ M.probability d m _ hB (thirdPowerTail m)
      (KidneyCoreAux.tail3_ne_top m) (KidneyCoreAux.tail3_mul_le m) G hP hgood hall
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hlog2 : Real.log (m + 2 : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      rw [← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith)
      rw [show ((m : ℝ) ^ (2 : ℝ)) = (m : ℝ) ^ 2 by norm_cast]
      nlinarith
    have hmono : logarithmicBound C₁ m + 1 ≤ 2 * (C₁ + 2) * Real.log (m : ℝ) := by
      unfold logarithmicBound
      have := KidneyCoreAux.one_le_two_log m
      nlinarith
    have hmono' : logarithmicBound C₁ m ≤ 2 * (C₁ + 2) * Real.log (m : ℝ) := by linarith
    refine ⟨h1.trans hmono, le_trans h2 (measure_mono fun ω hω => ?_), hpareto⟩
    simp only [Set.mem_setOf_eq] at hω ⊢
    linarith
  · have hzero : ∀ ω, d ω = 0 := by
      intro ω
      have h := KidneyCoreAux.oddCycleNumber_eq_zero_of_card_le
        (by rw [← Nat.card_eq_fintype_card]; omega) (hν ω)
      have := hdν ω
      omega
    have hlog : Real.log (m : ℝ) = 0 := by
      interval_cases m <;> simp
    refine ⟨?_, ?_, hpareto⟩
    · simp [hzero, hlog]
    · have : {ω | (d ω : ℝ) ≤ 2 * (C₁ + 2) * Real.log (m : ℝ)} = Set.univ := by
        ext ω; simp [hzero, hlog]
      rw [this, M.probability]
      exact tsub_le_self
