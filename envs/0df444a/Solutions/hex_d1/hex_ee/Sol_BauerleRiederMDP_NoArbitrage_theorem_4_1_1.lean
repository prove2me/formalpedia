-- Prove2me | solution 1 for BauerleRiederMDP.NoArbitrage.theorem_4_1_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:31:56.481257+00:00
-- url     : https://prove2.me/submissions/2571321f-ead7-4dc6-9681-42539a56d12b

import Mathlib
import Definitions.hex_c8.hex_99.Def_BauerleRiederMDP_NoArbitrage_FinancialMarket_ArbitrageFree
import Definitions.hex_05.hex_7a.Def_BauerleRiederMDP_NoArbitrage_IsUtilityFunction
import Definitions.hex_34.hex_13.Def_BauerleRiederMDP_NoArbitrage_valueFunction

open MeasureTheory

namespace BRNoArbCounterexample

open BauerleRiederMDP.NoArbitrage

/-- Two equally likely states. -/
noncomputable def P0 : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false

lemma P0_apply (s : Set Bool) :
    P0 s = ENNReal.ofReal (1 / 2) * s.indicator 1 true +
      ENNReal.ofReal (1 / 2) * s.indicator 1 false := by
  simp [P0, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]

instance : IsProbabilityMeasure P0 := by
  constructor
  rw [P0_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma ae_P0 (p : Bool → Prop) : (∀ᵐ ω ∂P0, p ω) ↔ p true ∧ p false := by
  rw [ae_iff, P0_apply]
  constructor
  · intro h
    have h1 := (add_eq_zero.1 h).1
    have h2 := (add_eq_zero.1 h).2
    refine ⟨?_, ?_⟩
    · by_contra hc
      have : ({a | ¬p a} : Set Bool).indicator (1 : Bool → ENNReal) true = 1 :=
        Set.indicator_of_mem (by simpa using hc) _
      rw [this] at h1; simp at h1
    · by_contra hc
      have : ({a | ¬p a} : Set Bool).indicator (1 : Bool → ENNReal) false = 1 :=
        Set.indicator_of_mem (by simpa using hc) _
      rw [this] at h2; simp at h2
  · rintro ⟨ht, hf⟩
    have e1 : ({a | ¬p a} : Set Bool).indicator (1 : Bool → ENNReal) true = 0 :=
      Set.indicator_of_notMem (by simpa using ht) _
    have e2 : ({a | ¬p a} : Set Bool).indicator (1 : Bool → ENNReal) false = 0 :=
      Set.indicator_of_notMem (by simpa using hf) _
    rw [e1, e2]; simp

lemma lintegral_P0 (g : Bool → ENNReal) :
    ∫⁻ ω, g ω ∂P0 = ENNReal.ofReal (1 / 2) * g true + ENNReal.ofReal (1 / 2) * g false := by
  simp [P0, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

/-- The filtration with `𝓕_0 = {∅, Ω}` and `𝓕_n = 2^Ω` for `n ≥ 1`. -/
def Fil : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := fun n => if n = 0 then ⊥ else ⊤
  mono' := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' := by
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, if_false]
      exact le_top

/-- One stock with `R̃ = 2` in state `true` and `R̃ = 1/2` in state `false`; interest `0`. -/
noncomputable def M0 : FinancialMarket Bool P0 1 where
  N := 1
  F := Fil
  F_zero := by simp [Fil]
  i := fun _ => 0
  i_nonneg := by intros; exact le_rfl
  s0 := fun _ => 1
  s0_pos := by intros; norm_num
  Rt := fun _ ω _ => if ω then 2 else 1 / 2
  Rt_meas := by intros; exact measurable_of_countable _
  Rt_pos := by
    intros
    rw [ae_P0]
    refine ⟨fun k => ?_, fun k => ?_⟩ <;> norm_num
  price_adapted := by
    intro n hn k
    interval_cases n
    · simp
    · have : Fil 1 = ⊤ := by simp [Fil]
      change Measurable[Fil 1] _
      rw [this]
      exact measurable_from_top

lemma const_of_bot {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : Bool → β) (hf : Measurable[⊥] f) : f true = f false := by
  have h := hf (measurableSet_singleton (f true))
  rcases MeasurableSpace.measurableSet_bot_iff.1 h with h | h
  · have : true ∈ f ⁻¹' {f true} := by simp
    rw [h] at this; exact absurd this (Set.notMem_empty _)
  · have : false ∈ f ⁻¹' {f true} := by rw [h]; trivial
    simpa [eq_comm] using this

lemma arbitrageFree : M0.ArbitrageFree := by
  rintro ⟨φ, -, h0, hpos, hgt⟩
  have hF0 : M0.F 0 = ⊥ := M0.F_zero
  have m0 := φ.φ0_adapted 0 (by simp [M0])
  have m1 := φ.φ_adapted 0 (by simp [M0])
  rw [hF0] at m0 m1
  have c0 := const_of_bot _ m0
  have c1 : φ.φ 0 true 0 = φ.φ 0 false 0 := by
    have := const_of_bot _ m1
    rw [this]
  have hw0t := h0 true
  have hw0f := h0 false
  simp only [Portfolio.wealth, Fin.sum_univ_one] at hw0t hw0f
  have hN : M0.N = 1 := rfl
  rw [hN, ae_P0] at hpos
  simp only [Portfolio.wealth, Fin.sum_univ_one, M0] at hpos
  obtain ⟨ht, hf⟩ := hpos
  norm_num at ht hf
  have hz : ∀ ω, φ.wealth M0.N ω = 0 := by
    intro ω
    rw [hN]
    cases ω <;> simp only [Portfolio.wealth, Fin.sum_univ_one, M0] <;> norm_num <;> nlinarith
  have : {ω | 0 < φ.wealth M0.N ω} = ∅ := by
    ext ω; simp [hz ω]
  rw [this] at hgt
  simp at hgt

/-- The utility `U(y) = log(10 + y)` on `(0, ∞)`. -/
noncomputable def U0 (y : ℝ) : ℝ := Real.log (10 + y)

lemma isUtility : IsUtilityFunction (Set.Ioi 0) U0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    exact Real.log_lt_log (by linarith) (by linarith)
  · refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    simp only [Set.mem_Ioi] at hx hy
    have := strictConcaveOn_log_Ioi.2 (x := 10 + x) (y := 10 + y) (by simp; linarith)
      (by simp; linarith) (by intro h; apply hxy; linarith) ha hb hab
    simp only [smul_eq_mul, U0] at this ⊢
    convert this using 2
    have : a * (10 + x) + b * (10 + y) = 10 + (a * x + b * y) := by
      rw [show (10 : ℝ) + (a * x + b * y) = (a + b) * 10 + (a * x + b * y) by rw [hab]; ring]
      ring
    rw [this]
  · apply ContinuousOn.log (by fun_prop)
    intro x hx; simp only [Set.mem_Ioi] at hx; linarith

lemma integrable_R : Integrable (M0.relRisk 1) P0 := Integrable.of_finite

lemma wealth_eq (a : Fin 1 → ℝ) (ω : Bool) :
    (1 + M0.i 1) * (1 + ∑ k, a k * M0.relRisk 1 ω k) =
      if ω then 1 + a 0 else 1 - a 0 / 2 := by
  cases ω <;> simp [M0, FinancialMarket.relRisk] <;> ring

lemma mem_D (a : Fin 1 → ℝ) : a ∈ admissibleSet M0 (Set.Ioi 0) 1 ↔ -1 < a 0 ∧ a 0 < 2 := by
  simp only [admissibleSet, Set.mem_ofPred_eq]
  simp_rw [wealth_eq]
  rw [ae_P0]
  simp only [if_true, Set.mem_Ioi]
  constructor
  · rintro ⟨h1, h2⟩
    simp at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    simp
    constructor <;> linarith

lemma eu_eq (a : Fin 1 → ℝ) (h1 : -1 < a 0) (h2 : a 0 < 2) :
    expectedUtility M0 U0 1 a =
      ((ENNReal.ofReal ((Real.log ((11 + a 0) * (11 - a 0 / 2))) / 2) : ENNReal) : EReal) := by
  simp only [expectedUtility]
  simp_rw [wealth_eq]
  rw [lintegral_P0, lintegral_P0]
  simp only [if_true, U0]
  have l1 : 0 < Real.log (10 + (1 + a 0)) := Real.log_pos (by linarith)
  have l2 : 0 < Real.log (10 + (1 - a 0 / 2)) := Real.log_pos (by linarith)
  have z1 : ENNReal.ofReal (-Real.log (10 + (1 + a 0))) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
  have z2 : ENNReal.ofReal (-Real.log (10 + if false = true then 1 + a 0 else 1 - a 0 / 2)) = 0 :=
    ENNReal.ofReal_of_nonpos (by simp; linarith)
  rw [z1, z2]
  simp only [mul_zero, add_zero, EReal.coe_ennreal_zero, sub_zero]
  congr 1
  simp only [Bool.false_eq_true, if_false]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [Real.log_mul (by linarith) (by linarith)]
  ring_nf

lemma no_optimum (a : Fin 1 → ℝ) (ha : a ∈ admissibleSet M0 (Set.Ioi 0) 1)
    (hopt : expectedUtility M0 U0 1 a = valueFunction M0 (Set.Ioi 0) U0 1) : False := by
  obtain ⟨h1, h2⟩ := (mem_D a).1 ha
  set a' : Fin 1 → ℝ := fun _ => (a 0 + 2) / 2 with ha'
  have h1' : -1 < a' 0 := by simp [ha']; linarith
  have h2' : a' 0 < 2 := by simp [ha']; linarith
  have hmem : a' ∈ admissibleSet M0 (Set.Ioi 0) 1 := (mem_D a').2 ⟨h1', h2'⟩
  have hle : expectedUtility M0 U0 1 a' ≤ valueFunction M0 (Set.Ioi 0) U0 1 :=
    le_iSup₂ (f := fun b (_ : b ∈ admissibleSet M0 (Set.Ioi 0) 1) => expectedUtility M0 U0 1 b)
      a' hmem
  rw [← hopt, eu_eq a h1 h2, eu_eq a' h1' h2', EReal.coe_ennreal_le_coe_ennreal_iff] at hle
  have hpos : 0 < Real.log ((11 + a' 0) * (11 - a' 0 / 2)) / 2 := by
    have : 1 < (11 + a' 0) * (11 - a' 0 / 2) := by nlinarith
    have := Real.log_pos this
    linarith
  rw [ENNReal.ofReal_le_ofReal_iff'] at hle
  have hlt : Real.log ((11 + a 0) * (11 - a 0 / 2)) < Real.log ((11 + a' 0) * (11 - a' 0 / 2)) := by
    apply Real.log_lt_log (by nlinarith)
    simp only [ha']
    nlinarith
  rcases hle with hle | hle <;> linarith

end BRNoArbCounterexample

open MeasureTheory BauerleRiederMDP.NoArbitrage BRNoArbCounterexample in
theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} (M : FinancialMarket Ω P d) (_hN : M.N = 1)
    (dom : Set ℝ) (_hdom : dom = Set.Ici 0 ∨ dom = Set.Ioi 0)
    (U : ℝ → ℝ) (_hU : IsUtilityFunction dom U)
    (_hR : Integrable (M.relRisk 1) P),
    (M.ArbitrageFree ↔
      ∃ f : dom → (Fin d → ℝ), Measurable f ∧
        ∀ x : dom, f x ∈ admissibleSet M dom x ∧
          expectedUtility M U x (f x) = valueFunction M dom U x) ∧
    (M.ArbitrageFree →
      ∃ w : ℝ → ℝ, (∀ x ∈ dom, valueFunction M dom U x = (w x : EReal)) ∧
        StrictMonoOn w dom ∧ StrictConcaveOn ℝ dom w ∧ ContinuousOn w dom)) := by
  intro h
  obtain ⟨f, -, hf⟩ := (h M0 rfl (Set.Ioi 0) (Or.inr rfl) U0 isUtility integrable_R).1.1
    arbitrageFree
  have hx : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  obtain ⟨hmem, hopt⟩ := hf ⟨1, hx⟩
  exact no_optimum _ hmem hopt
