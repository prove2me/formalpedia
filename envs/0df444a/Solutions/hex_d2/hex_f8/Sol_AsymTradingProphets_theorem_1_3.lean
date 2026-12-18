-- Prove2me | solution 1 for AsymTradingProphets.theorem_1_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:15:47.763658+00:00
-- url     : https://prove2.me/submissions/8cb0b347-d3b5-45a0-a5b2-8c396e7d8fb1

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace AsymTradingProphets
namespace CE12

/-- Buying offered at price `-2`, selling at price `-1`. -/
noncomputable def bA : WithTop ℝ := ((-2 : ℝ) : WithTop ℝ)
@[simp] lemma bA_ne_top : bA ≠ ⊤ := WithTop.coe_ne_top
@[simp] lemma top_ne_bA : (⊤ : WithTop ℝ) ≠ bA := WithTop.top_ne_coe
@[simp] lemma untopD_bA : bA.untopD 0 = -2 := rfl
noncomputable def tA : PriceTuple := (bA, (-1 : ℝ))
/-- No buying, selling at price `-1`. -/
noncomputable def tN : PriceTuple := (⊤, (-1 : ℝ))

lemma tN_ne_tA : tN ≠ tA := by
  simp [tN, tA]

noncomputable def mu : Measure PriceTuple :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac tA + (2 : ℝ≥0∞)⁻¹ • Measure.dirac tN

instance : IsProbabilityMeasure mu :=
  ⟨by simp [mu, ENNReal.inv_two_add_inv_two]⟩

noncomputable def Dm : ProbabilityMeasure PriceTuple := ⟨mu, inferInstance⟩

noncomputable abbrev inst : Instance where
  T := 2
  B := 1
  B0 := 1
  D := fun _ => Dm
  one_le_B := le_rfl
  B0_le_B := le_rfl

lemma law_eq : inst.law = Measure.pi (fun _ : Fin 2 => mu) := rfl

instance : IsProbabilityMeasure inst.law := by rw [law_eq]; infer_instance

lemma ae_mu : ∀ᵐ p ∂mu, p = tA ∨ p = tN := by
  rw [mu, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]; simp
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]; simp

lemma ae_law' : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 => mu), ∀ t : Fin 2, x t = tA ∨ x t = tN := by
  rw [ae_all_iff]
  intro t
  have hmp := measurePreserving_eval (fun _ : Fin 2 => mu) t
  refine ae_of_ae_map (p := fun y : PriceTuple => y = tA ∨ y = tN) (measurable_pi_apply (X := fun _ : Fin 2 => PriceTuple) t).aemeasurable ?_
  rw [show Measure.map (fun x : Fin 2 → PriceTuple => x t) (Measure.pi fun _ => mu) = mu from hmp.map_eq]
  exact ae_mu

lemma ae_law : ∀ᵐ x ∂inst.law, ∀ t : Fin 2, x t = tA ∨ x t = tN := ae_law'

lemma integral_mu (f : PriceTuple → ℝ) : ∫ p, f p ∂mu = (1/2) * f tA + (1/2) * f tN := by
  rw [mu, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]
  · simp
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

/-- The two-step profit bound, for any actions. -/
lemma two_step (a1 a2 : Action) (p q : PriceTuple) (hp : p = tA ∨ p = tN) (hq : q = tA ∨ q = tN) :
    (applyAction 1 q a2 (applyAction 1 p a1 1 0).1 (applyAction 1 p a1 1 0).2).2 ≤
      (if a1 = .sell then (1:ℝ) else 0) * (if q = tA then (1:ℝ) else -1) := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> cases a1 <;> cases a2 <;>
    simp [applyAction, tA, tN] <;> norm_num

lemma run_two (π : Policy) (I0 : ℕ) (p q : PriceTuple) :
    runFrom 1 π I0 [p, q] =
      step 1 π (step 1 π ⟨[], I0, 0⟩ p) q := rfl

lemma profit_bound (π : Policy) (x : Fin 2 → PriceTuple) (h : ∀ t, x t = tA ∨ x t = tN) :
    (runFrom 1 π 1 (List.ofFn x)).profit ≤
      (if π [x 0] 1 = .sell then (1:ℝ) else 0) * (if x 1 = tA then (1:ℝ) else -1) := by
  have hl : List.ofFn x = [x 0, x 1] := by simp [List.ofFn_succ]
  rw [hl, run_two]
  simp only [step, List.nil_append]
  exact two_step _ _ _ _ (h 0) (h 1)

/-- The offline optimum on the support. -/
lemma opt_eq (x : Fin 2 → PriceTuple) (h : ∀ t, x t = tA ∨ x t = tN) :
    inst.OPT x = if x 1 = tA then 1 else 0 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a _
    have := profit_bound (openLoop a) x h
    refine this.trans ?_
    split_ifs <;> norm_num
  · have hl : List.ofFn x = [x 0, x 1] := by simp [List.ofFn_succ]
    split_ifs with h1
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (![Action.sell, Action.buy])))
      simp only [Instance.offlineProfit, hl, run_two, inst]
      simp only [step, List.nil_append, openLoop]
      rcases h 0 with h0 | h0 <;> simp [applyAction, h0, h1, tA, tN] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (fun _ => Action.skip)))
      simp only [Instance.offlineProfit, hl, run_two, inst]
      simp [step, openLoop, applyAction]

lemma meas_ind (c d : ℝ) : Measurable fun p : PriceTuple => if p = tA then c else d :=
  Measurable.ite (measurableSet_singleton tA) measurable_const measurable_const

lemma opt_ae : inst.OPT =ᵐ[inst.law] fun x => if x 1 = tA then (1:ℝ) else 0 := by
  filter_upwards [ae_law] with x hx using opt_eq x hx

lemma integrable_ind : Integrable (fun x : Fin 2 → PriceTuple => if x 1 = tA then (1:ℝ) else 0)
    inst.law := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
  · exact ((meas_ind 1 0).comp (measurable_pi_apply 1)).aestronglyMeasurable
  · split_ifs <;> simp

lemma integrable_opt : Integrable inst.OPT inst.law :=
  integrable_ind.congr opt_ae.symm

lemma prod_two (f g : PriceTuple → ℝ) :
    ∫ x, f (x 0) * g (x 1) ∂inst.law = (∫ p, f p ∂mu) * (∫ p, g p ∂mu) := by
  rw [law_eq]
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i : Fin 2 => if i = 0 then f else g)
    (μ := fun _ => mu)
  simpa [Fin.prod_univ_two] using this

lemma expectedOPT_eq : inst.expectedOPT = 1 / 2 := by
  rw [Instance.expectedOPT, integral_congr_ae opt_ae]
  have := prod_two (fun _ => 1) (fun p => if p = tA then (1:ℝ) else 0)
  simp only [one_mul] at this
  rw [this, integral_mu, integral_mu]
  simp [tN_ne_tA]
  norm_num

lemma alg_nonpos (A : OnlineAlgorithm) : A.expectedProfit inst ≤ 0 := by
  unfold OnlineAlgorithm.expectedProfit OnlineAlgorithm.expectedProfitFrom
  by_cases hi : Integrable (A.profitFrom inst inst.B0) (A.jointLaw inst)
  · rw [OnlineAlgorithm.jointLaw] at hi ⊢
    rw [integral_prod _ hi]
    apply integral_nonpos_of_ae
    filter_upwards [hi.prod_right_ae] with ω hω
    -- inner integral
    set cA : ℝ := if A.act ω [tA] 1 = .sell then 1 else 0
    set cN : ℝ := if A.act ω [tN] 1 = .sell then 1 else 0
    let G : (Fin 2 → PriceTuple) → ℝ := fun x =>
      (if x 0 = tA then cA else cN) * (if x 1 = tA then (1:ℝ) else -1)
    have hG : Integrable G inst.law := by
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun x => ?_)
      · exact (((meas_ind cA cN).comp (measurable_pi_apply 0)).mul
          ((meas_ind 1 (-1)).comp (measurable_pi_apply 1))).aestronglyMeasurable
      · simp only [G, cA, cN]; split_ifs <;> simp
    have hle : ∫ x, A.profitFrom inst inst.B0 (ω, x) ∂inst.law ≤ ∫ x, G x ∂inst.law := by
      apply integral_mono_ae hω hG
      filter_upwards [ae_law] with x hx
      have := profit_bound (A.act ω) x hx
      simp only [OnlineAlgorithm.profitFrom]
      refine this.trans (le_of_eq ?_)
      simp only [G, cA, cN]
      rcases hx 0 with h0 | h0 <;> simp [h0, tN_ne_tA]
    refine hle.trans (le_of_eq ?_)
    simp only [G]
    rw [prod_two (fun p => if p = tA then cA else cN) (fun p => if p = tA then (1:ℝ) else -1),
      integral_mu (fun p => if p = tA then (1:ℝ) else -1)]
    simp [tN_ne_tA]
  · rw [integral_undef hi]

end CE12
end AsymTradingProphets

open AsymTradingProphets in
theorem solution : ¬ (∀ (I : Instance), I.B = 1 → I.B0 = 1 →
    (∀ t t' : Fin I.T, I.D t = I.D t') → Integrable I.OPT I.law →
    ∃ A : OnlineAlgorithm, A.IntegrableFrom I I.B0 ∧
      (1 / 4 : ℝ) * I.expectedOPT ≤ A.expectedProfit I) := by
  intro h
  obtain ⟨A, -, hA⟩ := h CE12.inst rfl rfl (fun _ _ => rfl) CE12.integrable_opt
  have h1 := CE12.alg_nonpos A
  rw [CE12.expectedOPT_eq] at hA
  linarith
