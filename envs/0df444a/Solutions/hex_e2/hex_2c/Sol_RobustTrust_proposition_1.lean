-- Prove2me | solution 1 for RobustTrust.proposition_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:43:18.301484+00:00
-- url     : https://prove2.me/submissions/eb1c0c67-9e2a-4c0d-9838-e2f8a54501ea

import Mathlib
import Definitions.hex_17.hex_45.Def_RobustTrust_Binary

open MeasureTheory ProbabilityTheory Set
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace RobustTrust
namespace D1

/-! ### The quadratic scoring rule (copied from the proof of `regular_problem_exists`) -/
section score
variable {Ω : Type} [Fintype Ω]

instance : CompactSpace (Belief Ω) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ Ω)

noncomputable abbrev scoreD (Ω : Type) [Fintype Ω] : DecisionProblem Ω where
  Θ := Unit
  A := Belief Ω
  f := fun _ => Measure.dirac ()
  u := fun a ω _ => 2 * a.1 ω - ∑ ω', a.1 ω' ^ 2

lemma cont_coord (ω : Ω) : Continuous (fun a : Belief Ω => a.1 ω) :=
  (continuous_apply ω).comp continuous_subtype_val

lemma cont_u (ω : Ω) : Continuous (fun a : Belief Ω => 2 * a.1 ω - ∑ ω', a.1 ω' ^ 2) :=
  (continuous_const.mul (cont_coord ω)).sub
    (continuous_finsetSum _ (fun ω' _ => (cont_coord ω').pow 2))

lemma cont_sq (μ : Belief Ω) : Continuous (fun a : Belief Ω => ∑ ω, (a.1 ω - μ.1 ω) ^ 2) :=
  continuous_finsetSum _ (fun ω _ => ((cont_coord ω).sub continuous_const).pow 2)

lemma payoffProfile_eq (σ : PrivStrat (scoreD Ω)) (ω : Ω) :
    payoffProfile (scoreD Ω) σ ω = ∫ a, (2 * a.1 ω - ∑ ω', a.1 ω' ^ 2) ∂(σ.1 ()) := by
  unfold payoffProfile
  show ∫ θ, ∫ a, (2 * a.1 ω - ∑ ω', a.1 ω' ^ 2) ∂(σ.1 θ) ∂(Measure.dirac ()) = _
  rw [integral_dirac]

lemma integrable_of_cont (ν : Measure (Belief Ω)) [IsFiniteMeasure ν] (g : Belief Ω → ℝ)
    (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

lemma privPayoff_eq (σ : PrivStrat (scoreD Ω)) (μ : Belief Ω) :
    privPayoff (scoreD Ω) σ μ = ∑ ω, μ.1 ω ^ 2 - ∫ a, ∑ ω, (a.1 ω - μ.1 ω) ^ 2 ∂(σ.1 ()) := by
  have hσ := σ.2
  haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
  unfold privPayoff dot
  simp_rw [payoffProfile_eq]
  have hsum : ∑ ω, μ.1 ω = 1 := μ.2.2
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · rw [show ∑ ω, μ.1 ω ^ 2 = ∫ _a : Belief Ω, ∑ ω, μ.1 ω ^ 2 ∂(σ.1 ()) by simp]
    rw [← integral_sub]
    · congr 1; funext a
      have : ∑ ω, μ.1 ω * (2 * a.1 ω - ∑ ω', a.1 ω' ^ 2)
          = 2 * ∑ ω, μ.1 ω * a.1 ω - (∑ ω, μ.1 ω) * ∑ ω', a.1 ω' ^ 2 := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; funext ω; ring
      rw [this, hsum]
      have : ∑ ω, (a.1 ω - μ.1 ω) ^ 2 = ∑ ω, a.1 ω ^ 2 - 2 * ∑ ω, μ.1 ω * a.1 ω + ∑ ω, μ.1 ω ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        congr 1; funext ω; ring
      rw [this]; ring
    · exact integrable_const _
    · exact integrable_of_cont _ _ (cont_sq μ)
  · intro ω _
    exact integrable_of_cont _ _ (continuous_const.mul (cont_u ω))

/-- The truthful strategy `δ_μ`. -/
noncomputable def truth (μ : Belief Ω) : PrivStrat (scoreD Ω) :=
  ⟨Kernel.const Unit (Measure.dirac μ), by infer_instance⟩

lemma truth_payoff (μ : Belief Ω) : privPayoff (scoreD Ω) (truth μ) μ = ∑ ω, μ.1 ω ^ 2 := by
  rw [privPayoff_eq]
  have : (truth μ).1 () = Measure.dirac μ := rfl
  rw [this, integral_dirac]; simp

lemma bo_ae (σ : PrivStrat (scoreD Ω)) (μ : Belief Ω) (h : IsBayesOptimal (scoreD Ω) μ σ) :
    ∀ᵐ a ∂(σ.1 ()), a = μ := by
  have hσ := σ.2
  haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
  have h1 := h (truth μ)
  rw [truth_payoff, privPayoff_eq] at h1
  have hnn : 0 ≤ᵐ[σ.1 ()] fun a : Belief Ω => ∑ ω, (a.1 ω - μ.1 ω) ^ 2 :=
    Filter.Eventually.of_forall (fun a => Finset.sum_nonneg (fun ω _ => sq_nonneg _))
  have hint : Integrable (fun a : Belief Ω => ∑ ω, (a.1 ω - μ.1 ω) ^ 2) (σ.1 ()) :=
    integrable_of_cont _ _ (cont_sq μ)
  have h0 : ∫ a, ∑ ω, (a.1 ω - μ.1 ω) ^ 2 ∂(σ.1 ()) = 0 :=
    le_antisymm (by linarith) (integral_nonneg_of_ae hnn)
  have := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0
  filter_upwards [this] with a ha
  have hz : ∑ ω, (a.1 ω - μ.1 ω) ^ 2 = 0 := ha
  apply Subtype.ext; funext ω
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => sq_nonneg (a.1 ω - μ.1 ω))).1 hz ω
    (Finset.mem_univ _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  linarith

lemma bo_unique (σ : PrivStrat (scoreD Ω)) (μ μ' : Belief Ω) (h : IsBayesOptimal (scoreD Ω) μ σ)
    (h' : IsBayesOptimal (scoreD Ω) μ' σ) : μ = μ' := by
  have hσ := σ.2
  haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
  obtain ⟨a, ha, ha'⟩ := ((bo_ae σ μ h).and (bo_ae σ μ' h')).exists
  exact ha.symm.trans ha'

lemma bo_profile (σ : PrivStrat (scoreD Ω)) (μ : Belief Ω) (h : IsBayesOptimal (scoreD Ω) μ σ) :
    payoffProfile (scoreD Ω) σ = fun ω => 2 * μ.1 ω - ∑ ω', μ.1 ω' ^ 2 := by
  have hσ := σ.2
  haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
  funext ω
  rw [payoffProfile_eq]
  rw [integral_congr_ae (g := fun _ => 2 * μ.1 ω - ∑ ω', μ.1 ω' ^ 2)
    (by filter_upwards [bo_ae σ μ h] with a ha; rw [ha])]
  simp

lemma adm [Nonempty Ω] : (scoreD Ω).IsAdmissible := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    exact ⟨⟨Pi.single ω₀ 1, fun ω => by by_cases h : ω = ω₀ <;> simp [h, Pi.single_apply],
      by simp [Pi.single_apply]⟩⟩
  · intro ω; show IsProbabilityMeasure (Measure.dirac ()); infer_instance
  · intro ω
    show Measurable (fun p : Belief Ω × Unit => 2 * p.1.1 ω - ∑ ω', p.1.1 ω' ^ 2)
    exact ((cont_u ω).comp continuous_fst).measurable
  · intro ω θ; exact cont_u ω
  · intro ω; exact Integrable.of_finite

lemma reg : IsRegular (scoreD Ω) := by
  refine ⟨fun μ σ σ' h h' => ?_, fun σ μ μ' _ _ hne h h' => hne (bo_unique σ μ μ' h h')⟩
  rw [bo_profile σ μ h, bo_profile σ' μ h']

lemma indirectU_eq (μ : Belief Ω) : indirectU (scoreD Ω) μ = ∑ ω, μ.1 ω ^ 2 := by
  unfold indirectU
  haveI : Nonempty (PrivStrat (scoreD Ω)) := ⟨truth μ⟩
  refine le_antisymm (ciSup_le fun σ => ?_) ?_
  · have hσ := σ.2
    haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
    rw [privPayoff_eq]
    have : 0 ≤ ∫ a, ∑ ω, (a.1 ω - μ.1 ω) ^ 2 ∂(σ.1 ()) :=
      integral_nonneg (fun a => Finset.sum_nonneg (fun ω _ => sq_nonneg (a.1 ω - μ.1 ω)))
    linarith
  · rw [← truth_payoff μ]
    refine le_ciSup (f := fun σ => privPayoff (scoreD Ω) σ μ) ⟨∑ ω, μ.1 ω ^ 2, ?_⟩ (truth μ)
    rintro _ ⟨σ, rfl⟩
    have hσ := σ.2
    haveI : IsProbabilityMeasure (σ.1 ()) := hσ.isProbabilityMeasure ()
    show privPayoff (scoreD Ω) σ μ ≤ _
    rw [privPayoff_eq]
    have : 0 ≤ ∫ a, ∑ ω, (a.1 ω - μ.1 ω) ^ 2 ∂(σ.1 ()) :=
      integral_nonneg (fun a => Finset.sum_nonneg (fun ω _ => sq_nonneg (a.1 ω - μ.1 ω)))
    linarith

end score

/-! ### Binary beliefs -/

noncomputable abbrev sD : DecisionProblem (Fin 2) := scoreD (Fin 2)

lemma bb1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (binBelief x).1 1 = x := by
  simp [binBelief, max_eq_right hx.1, min_eq_left hx.2, hx.1, hx.2]

lemma bb0 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (binBelief x).1 0 = 1 - x := by
  simp [binBelief, max_eq_right hx.1, min_eq_left hx.2, hx.1, hx.2]

lemma coord_mem (m : Belief (Fin 2)) (i : Fin 2) : m.1 i ∈ Icc (0:ℝ) 1 :=
  ⟨m.2.1 i, by
    have h := m.2.2
    rw [← h]
    exact Finset.single_le_sum (fun j _ => m.2.1 j) (Finset.mem_univ i)⟩

lemma c0 (m : Belief (Fin 2)) : m.1 0 = 1 - m.1 1 := by
  have h := m.2.2
  rw [Fin.sum_univ_two] at h
  linarith

lemma bb_coord (m : Belief (Fin 2)) : binBelief (m.1 1) = m := by
  apply Subtype.ext; funext i
  fin_cases i
  · show (binBelief (m.1 1)).1 0 = m.1 0
    rw [bb0 (coord_mem m 1), c0]
  · show (binBelief (m.1 1)).1 1 = m.1 1
    rw [bb1 (coord_mem m 1)]

lemma bel_ext {m m' : Belief (Fin 2)} (h : m.1 1 = m'.1 1) : m = m' := by
  rw [← bb_coord m, ← bb_coord m', h]

lemma binU_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : binU sD x = 2 * x ^ 2 - 2 * x + 1 := by
  unfold binU
  rw [indirectU_eq, Fin.sum_univ_two, bb0 hx, bb1 hx]
  ring

lemma dW {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : derivWithin (binU sD) (Icc 0 1) x = 4 * x - 2 := by
  rw [derivWithin_congr (f := fun y => 2 * y ^ 2 - 2 * y + 1) (fun y hy => binU_eq hy) (binU_eq hx)]
  have hd : HasDerivAt (fun y : ℝ => 2 * y ^ 2 - 2 * y + 1) (4 * x - 2) x := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have := ((h1.const_mul 2).sub ((hasDerivAt_id' x).const_mul 2)).add_const 1
    exact this.congr_deriv (by ring)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

lemma V4 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : secondDeriv (binU sD) x = 4 := by
  unfold secondDeriv
  rw [derivWithin_congr (f := fun y => 4 * y - 2) (fun y hy => dW hy) (dW hx)]
  have hd : HasDerivAt (fun y : ℝ => 4 * y - 2) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul 4).sub_const 2
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)

noncomputable def one : ℝ → ℝ := fun _ => 1

lemma setting : IsBinarySetting sD (binTau one) one := by
  refine ⟨adm, continuousOn_const, fun _ _ => zero_lt_one, by simp [one], rfl, reg, ?_, ?_⟩
  · exact (show ContDiff ℝ 2 (fun y : ℝ => 2 * y ^ 2 - 2 * y + 1) by fun_prop).contDiffOn.congr
      (fun x hx => binU_eq hx)
  · intro x hx
    rw [V4 (Ioo_subset_Icc_self hx)]; norm_num

/-! ### The contradiction: an RR TRS with trust interval `[3/20, 17/20]` is impossible -/

noncomputable abbrev τ1 : Measure (Belief (Fin 2)) := binTau one

lemma cont_bb : Continuous binBelief := by
  unfold binBelief
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma tau_eq : τ1 = (volume.restrict (Icc (0:ℝ) 1)).map binBelief := by
  simp [τ1, binTau, one]

instance : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp [Real.volume_Icc]⟩

instance : IsProbabilityMeasure τ1 := by
  rw [tau_eq]; exact Measure.isProbabilityMeasure_map cont_bb.aemeasurable

lemma int_coord (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ s, g (s.1 1) ∂τ1 = ∫ x in Icc (0:ℝ) 1, g x := by
  rw [tau_eq, integral_map (f := fun s : Belief (Fin 2) => g (s.1 1)) cont_bb.aemeasurable
    (hg.comp (cont_coord (1 : Fin 2)).measurable).aestronglyMeasurable]
  exact setIntegral_congr_fun measurableSet_Icc (fun x hx => by simp [bb1 hx])

lemma tau_coord (S : Set ℝ) (hS : MeasurableSet S) :
    τ1 {s | s.1 1 ∈ S} = volume (S ∩ Icc 0 1) := by
  have hS' : MeasurableSet {s : Belief (Fin 2) | s.1 1 ∈ S} := (cont_coord (1 : Fin 2)).measurable hS
  rw [tau_eq, Measure.map_apply cont_bb.measurable hS', Measure.restrict_apply (cont_bb.measurable hS')]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩; rw [bb1 h2] at h1; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; rw [bb1 h2]; exact ⟨h1, h2⟩

lemma null_half : τ1 {s | s.1 1 = 1 / 2} = 0 := by
  have := tau_coord {1 / 2} (measurableSet_singleton _)
  simp only [mem_singleton_iff] at this
  rw [this]
  exact measure_mono_null inter_subset_left Real.volume_singleton

/-- the agent's payoff at type `x` from the Bayes-optimal action at belief `y` -/
def Fq (x y : ℝ) : ℝ := 1 - 2 * x + 4 * x * y - 2 * y ^ 2

noncomputable def yc (m : Belief (Fin 2)) : ℝ := max (3 / 20) (min (m.1 1) (17 / 20))

lemma yc_mem (m : Belief (Fin 2)) : yc m ∈ Icc (3 / 20 : ℝ) (17 / 20) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma yc01 (m : Belief (Fin 2)) : yc m ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [(yc_mem m).1], by linarith [(yc_mem m).2]⟩

lemma yc_A (m : Belief (Fin 2)) : m.1 1 ≤ 3 / 20 ↔ yc m = 3 / 20 := by
  unfold yc
  constructor
  · intro h; rw [min_eq_left (by linarith), max_eq_left h]
  · intro h
    by_contra h'
    push Not at h'
    have : 3 / 20 < min (m.1 1) (17 / 20) := lt_min h' (by norm_num)
    have := le_max_right (3 / 20 : ℝ) (min (m.1 1) (17 / 20))
    linarith

lemma yc_bb {x : ℝ} (hx : x ∈ Icc (3 / 20 : ℝ) (17 / 20)) : yc (binBelief x) = x := by
  unfold yc
  rw [bb1 ⟨by linarith [hx.1], by linarith [hx.2]⟩, min_eq_left hx.2, max_eq_right hx.1]

lemma cont_yc : Continuous yc :=
  continuous_const.max ((cont_coord (1 : Fin 2)).min continuous_const)

lemma vis_lo {lo hi : ℝ} (hlo : lo ∈ Icc (0:ℝ) 1) (hlh : lo ≤ hi) (m p : Belief (Fin 2))
    (hm : m.1 1 < lo) (hp : p ∈ visible (trustInterval lo hi) m) : p.1 1 = lo := by
  obtain ⟨hpT, hvis⟩ := hp
  have hpT' : p.1 1 ∈ Icc lo hi := hpT
  by_contra hne
  have hgt : lo < p.1 1 := lt_of_le_of_ne hpT'.1 (Ne.symm hne)
  set t := (lo - m.1 1) / (p.1 1 - m.1 1)
  have hd : 0 < p.1 1 - m.1 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
  have hq : binBelief lo ∈ trustInterval lo hi := by
    show (binBelief lo).1 1 ∈ Icc lo hi
    rw [bb1 hlo]; exact ⟨le_rfl, hlh⟩
  apply hvis t ht0 ht1 _ hq
  have key : t * (p.1 1 - m.1 1) = lo - m.1 1 := div_mul_cancel₀ _ hd.ne'
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [bb0 hlo, c0 m, c0 p]; linear_combination key
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [bb1 hlo]; linear_combination -key

lemma vis_hi {lo hi : ℝ} (hhi : hi ∈ Icc (0:ℝ) 1) (hlh : lo ≤ hi) (m p : Belief (Fin 2))
    (hm : hi < m.1 1) (hp : p ∈ visible (trustInterval lo hi) m) : p.1 1 = hi := by
  obtain ⟨hpT, hvis⟩ := hp
  have hpT' : p.1 1 ∈ Icc lo hi := hpT
  by_contra hne
  have hlt : p.1 1 < hi := lt_of_le_of_ne hpT'.2 hne
  set t := (m.1 1 - hi) / (m.1 1 - p.1 1)
  have hd : 0 < m.1 1 - p.1 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
  have hq : binBelief hi ∈ trustInterval lo hi := by
    show (binBelief hi).1 1 ∈ Icc lo hi
    rw [bb1 hhi]; exact ⟨hlh, le_rfl⟩
  apply hvis t ht0 ht1 _ hq
  have key : t * (m.1 1 - p.1 1) = m.1 1 - hi := div_mul_cancel₀ _ hd.ne'
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [bb0 hhi, c0 m, c0 p]; linear_combination -key
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [bb1 hhi]; linear_combination key

section
variable (σ : AgentStrat sD) (P : Belief (Fin 2) → Belief (Fin 2))
  (hT : IsTRS sD σ (trustInterval (3 / 20) (17 / 20)) P)
include hT

lemma trs_bo (m : Belief (Fin 2)) : IsBayesOptimal sD (binBelief (yc m)) (privAt sD σ m) := by
  by_cases hm : m ∈ trustInterval (3 / 20) (17 / 20)
  · have hm' : m.1 1 ∈ Icc (3 / 20 : ℝ) (17 / 20) := hm
    have : binBelief (yc m) = m := by
      apply bel_ext
      rw [bb1 (yc01 m)]
      unfold yc; rw [min_eq_left hm'.2, max_eq_right hm'.1]
    rw [this]; exact hT.2.2.2.1 m hm
  · obtain ⟨hvis, hbo⟩ := hT.2.2.2.2 m hm
    have hm' : ¬ (3 / 20 ≤ m.1 1 ∧ m.1 1 ≤ 17 / 20) := hm
    have : P m = binBelief (yc m) := by
      apply bel_ext
      rw [bb1 (yc01 m)]
      by_cases h1 : m.1 1 < 3 / 20
      · rw [vis_lo ⟨by norm_num, by norm_num⟩ (by norm_num) m (P m) h1 hvis]
        unfold yc; rw [min_eq_left (by linarith), max_eq_left h1.le]
      · have h2 : 17 / 20 < m.1 1 := by
          by_contra h2; push Not at h2; exact hm' ⟨by linarith, h2⟩
        rw [vis_hi ⟨by norm_num, by norm_num⟩ (by norm_num) m (P m) h2 hvis]
        unfold yc; rw [min_eq_right h2.le, max_eq_right (by norm_num)]
    rw [← this]; exact hbo

lemma dotF (s m : Belief (Fin 2)) : dot s.1 (stratProfile sD σ m) = Fq (s.1 1) (yc m) := by
  unfold stratProfile
  rw [bo_profile _ _ (trs_bo σ P hT m)]
  unfold dot Fq
  simp only [Fin.sum_univ_two]
  rw [c0 s, bb0 (yc01 m), bb1 (yc01 m)]
  ring

end

lemma Fq_bound {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : |Fq x y| ≤ 9 := by
  unfold Fq
  obtain ⟨hx0, hx1⟩ := hx; obtain ⟨hy0, hy1⟩ := hy
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hx0 hy0, mul_le_one₀ hx1 hy0 hy1]

lemma Fq_hi {x y : ℝ} (hx : 1 / 2 < x) (hy : y ∈ Icc (3 / 20 : ℝ) (17 / 20)) :
    Fq x (3 / 20) ≤ Fq x y ∧ (Fq x y = Fq x (3 / 20) → y = 3 / 20) := by
  have e : Fq x y - Fq x (3 / 20) = 2 * (y - 3 / 20) * (2 * x - y - 3 / 20) := by unfold Fq; ring
  have h2 : 0 < 2 * x - y - 3 / 20 := by linarith [hy.2]
  constructor
  · nlinarith [hy.1]
  · intro h
    have : 2 * (y - 3 / 20) * (2 * x - y - 3 / 20) = 0 := by linarith
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · linarith

lemma Fq_lo {x y : ℝ} (hx : x ≤ 1 / 2) (hy : y ∈ Icc (3 / 20 : ℝ) (17 / 20)) :
    Fq x (17 / 20) ≤ Fq x y := by
  have e : Fq x y - Fq x (17 / 20) = 2 * (17 / 20 - y) * (y + 17 / 20 - 2 * x) := by unfold Fq; ring
  nlinarith [hy.1, hy.2]

lemma Fq_lo' {x y : ℝ} (hx : x < 1 / 2) (hy : y ∈ Icc (3 / 20 : ℝ) (17 / 20))
    (h : Fq x y = Fq x (17 / 20)) : y = 17 / 20 := by
  have e : Fq x y - Fq x (17 / 20) = 2 * (17 / 20 - y) * (y + 17 / 20 - 2 * x) := by unfold Fq; ring
  have : 2 * (17 / 20 - y) * (y + 17 / 20 - 2 * x) = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · linarith
  · linarith [hy.1]

lemma meas_half : MeasurableSet {s : Belief (Fin 2) | 1 / 2 < s.1 1} :=
  measurableSet_lt measurable_const (cont_coord (1 : Fin 2)).measurable

/-- the reporting strategy: types above `1/2` send `3/20`, the others send `17/20` -/
noncomputable def βo : ReportStrat (Fin 2) :=
  ⟨Kernel.piecewise meas_half (Kernel.const _ (Measure.dirac (binBelief (3 / 20))))
    (Kernel.const _ (Measure.dirac (binBelief (17 / 20)))), by infer_instance⟩

noncomputable def gsel (s : Belief (Fin 2)) : ℝ := if 1 / 2 < s.1 1 then 3 / 20 else 17 / 20

lemma gsel_meas : Measurable gsel := Measurable.ite meas_half measurable_const measurable_const

lemma βo_int (s : Belief (Fin 2)) :
    ∫ m, Fq (s.1 1) (yc m) ∂(βo.1 s) = Fq (s.1 1) (gsel s) := by
  unfold βo gsel
  by_cases h : 1 / 2 < s.1 1
  · have h' : s ∈ {s : Belief (Fin 2) | 1 / 2 < s.1 1} := h
    simp only [Kernel.piecewise_apply, if_pos h', if_pos h, Kernel.const_apply]
    rw [integral_dirac, yc_bb ⟨by norm_num, by norm_num⟩]
  · have h' : s ∉ {s : Belief (Fin 2) | 1 / 2 < s.1 1} := h
    simp only [Kernel.piecewise_apply, if_neg h', if_neg h, Kernel.const_apply]
    rw [integral_dirac, yc_bb ⟨by norm_num, by norm_num⟩]

lemma gsel_le (s m : Belief (Fin 2)) : Fq (s.1 1) (gsel s) ≤ Fq (s.1 1) (yc m) := by
  unfold gsel
  split_ifs with h
  · exact (Fq_hi h (yc_mem m)).1
  · exact Fq_lo (not_lt.1 h) (yc_mem m)

lemma F2_cont : Continuous (fun p : Belief (Fin 2) × Belief (Fin 2) => Fq (p.1.1 1) (yc p.2)) := by
  unfold Fq
  have h1 : Continuous (fun p : Belief (Fin 2) × Belief (Fin 2) => p.1.1 1) :=
    (cont_coord (1 : Fin 2)).comp continuous_fst
  have h2 : Continuous (fun p : Belief (Fin 2) × Belief (Fin 2) => yc p.2) := cont_yc.comp continuous_snd
  fun_prop

/-- The adversarial strategy routes (almost) every type above `1/2` to messages `≤ 3/20` and every
type below `1/2` away from them. -/
lemma adv_route (σ : AgentStrat sD) (P : Belief (Fin 2) → Belief (Fin 2))
    (hT : IsTRS sD σ (trustInterval (3 / 20) (17 / 20)) P) (β : ReportStrat (Fin 2))
    (hadv : IsAdversarial sD τ1 (3 / 4) σ β) :
    ∀ᵐ s ∂τ1, (1 / 2 < s.1 1 → β.1 s {m | m.1 1 ≤ 3 / 20}ᶜ = 0) ∧
      (s.1 1 < 1 / 2 → β.1 s {m | m.1 1 ≤ 3 / 20} = 0) := by
  haveI := β.2
  have h := hadv βo
  unfold payoffV at h
  simp only [dotF σ P hT, βo_int] at h
  set Φ : Belief (Fin 2) → ℝ := fun s => ∫ m, Fq (s.1 1) (yc m) ∂(β.1 s)
  set Φo : Belief (Fin 2) → ℝ := fun s => Fq (s.1 1) (gsel s)
  have hΦm : Measurable Φ :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := β.1)
      F2_cont.measurable.stronglyMeasurable).measurable
  have hΦom : Measurable Φo := by
    have : Measurable (fun p : ℝ × ℝ => Fq p.1 p.2) := by unfold Fq; fun_prop
    exact this.comp ((cont_coord (1 : Fin 2)).measurable.prodMk gsel_meas)
  have hFb : ∀ s m : Belief (Fin 2), |Fq (s.1 1) (yc m)| ≤ 9 := fun s m =>
    Fq_bound (coord_mem s 1) (yc01 m)
  have hFi : ∀ s, Integrable (fun m => Fq (s.1 1) (yc m)) (β.1 s) := fun s =>
    integrable_of_cont _ _ (by have := cont_yc; unfold Fq; fun_prop)
  have hΦb : ∀ s, |Φ s| ≤ 9 := fun s => by
    have := norm_integral_le_of_norm_le_const (μ := β.1 s) (C := 9)
      (Filter.Eventually.of_forall fun m => (Real.norm_eq_abs _).symm ▸ hFb s m)
    simpa [Real.norm_eq_abs] using this
  have hΦob : ∀ s, |Φo s| ≤ 9 := fun s => by
    unfold Φo gsel; split_ifs
    · exact Fq_bound (coord_mem s 1) ⟨by norm_num, by norm_num⟩
    · exact Fq_bound (coord_mem s 1) ⟨by norm_num, by norm_num⟩
  have hΦi : Integrable Φ τ1 := Integrable.of_bound hΦm.aestronglyMeasurable 9
    (Filter.Eventually.of_forall fun s => (Real.norm_eq_abs _).symm ▸ hΦb s)
  have hΦoi : Integrable Φo τ1 := Integrable.of_bound hΦom.aestronglyMeasurable 9
    (Filter.Eventually.of_forall fun s => (Real.norm_eq_abs _).symm ▸ hΦob s)
  have hle : ∫ s, Φ s ∂τ1 ≤ ∫ s, Φo s ∂τ1 := by
    have : (1 - 3 / 4 : ℝ) * ∫ s, Φ s ∂τ1 ≤ (1 - 3 / 4) * ∫ s, Φo s ∂τ1 := by linarith
    exact le_of_mul_le_mul_left this (by norm_num)
  have hpt : ∀ s, Φo s ≤ Φ s := fun s => by
    have := integral_mono (μ := β.1 s) (integrable_const (Φo s)) (hFi s)
      (fun m => gsel_le s m)
    simpa using this
  have hzero : ∫ s, (Φ s - Φo s) ∂τ1 = 0 := by
    rw [integral_sub hΦi hΦoi]
    exact le_antisymm (by linarith) (by linarith [integral_mono hΦoi hΦi hpt])
  have hae := (integral_eq_zero_iff_of_nonneg (fun s => sub_nonneg.2 (hpt s))
    (hΦi.sub hΦoi)).1 hzero
  filter_upwards [hae] with s hs
  have hs' : ∫ m, (Fq (s.1 1) (yc m) - Φo s) ∂(β.1 s) = 0 := by
    rw [integral_sub (f := fun m => Fq (s.1 1) (yc m)) (g := fun _ => Φo s) (hFi s)
      (integrable_const _), integral_const]
    simp only [Pi.sub_apply, Pi.zero_apply] at hs
    simp [Φ] at hs ⊢
    linarith
  have hae2 := (integral_eq_zero_iff_of_nonneg (fun m => sub_nonneg.2 (gsel_le s m))
    ((hFi s).sub (integrable_const _))).1 hs'
  constructor
  · intro h12
    refine measure_mono_null ?_ (ae_iff.1 hae2)
    intro m hm
    simp only [mem_compl_iff, mem_setOf_eq] at hm
    simp only [mem_setOf_eq, Pi.sub_apply, Pi.zero_apply]
    intro heq
    have : Fq (s.1 1) (yc m) = Fq (s.1 1) (3 / 20) := by
      simp only [Φo, gsel, if_pos h12] at heq; linarith
    exact hm ((yc_A m).2 ((Fq_hi h12 (yc_mem m)).2 this))
  · intro h12
    refine measure_mono_null ?_ (ae_iff.1 hae2)
    intro m hm
    simp only [mem_setOf_eq] at hm
    simp only [mem_setOf_eq, Pi.sub_apply, Pi.zero_apply]
    intro heq
    have : Fq (s.1 1) (yc m) = Fq (s.1 1) (17 / 20) := by
      simp only [Φo, gsel, if_neg (not_lt.2 h12.le)] at heq; linarith
    have := Fq_lo' h12 (yc_mem m) this
    rw [(yc_A m).1 hm] at this; norm_num at this

lemma msgLaw_real (τ : Measure (Belief (Fin 2))) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat (Fin 2)) (A : Set (Belief (Fin 2)))
    (hA : MeasurableSet A) :
    (msgLaw τ α β A).toReal = α * (τ A).toReal + (1 - α) * ∫ s, (β.1 s A).toReal ∂τ := by
  haveI := β.2
  unfold msgLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply hA β.1.aemeasurable, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2])]
    congr 2
    rw [integral_toReal]
    · exact (β.1.measurable_coe hA).aemeasurable
    · exact Filter.Eventually.of_forall (fun s => measure_lt_top _ _)
  · refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    calc ∫⁻ s, β.1 s A ∂τ ≤ ∫⁻ _s, 1 ∂τ := lintegral_mono (fun s => prob_le_one)
      _ = 1 := by simp

lemma set1 : Iic (3 / 20 : ℝ) ∩ Icc 0 1 = Icc 0 (3 / 20) := by
  ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩

lemma set2 : Icc (0:ℝ) 1 ∩ Iic (3 / 20) = Icc 0 (3 / 20) := by
  rw [inter_comm, set1]

lemma set3 : Icc (0:ℝ) 1 ∩ Ioi (1 / 2) = Ioc (1 / 2) 1 := by
  ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩

/-- No robustly rationalizable TRS has trust interval `[3/20, 17/20]` in this instance. -/
lemma core (σ : AgentStrat sD) (P : Belief (Fin 2) → Belief (Fin 2))
    (hT : IsTRS sD σ (trustInterval (3 / 20) (17 / 20)) P) (hR : IsRR sD τ1 (3 / 4) σ) : False := by
  obtain ⟨β, p, hβM, hadv, hpost, hbo⟩ := hR
  haveI := β.2
  set A := {m : Belief (Fin 2) | m.1 1 ≤ 3 / 20}
  have hA : MeasurableSet A := measurableSet_le (cont_coord (1 : Fin 2)).measurable measurable_const
  set M := adviserSupport τ1
  have hM : MeasurableSet M := Measure.isClosed_support.measurableSet
  have hτM : τ1 Mᶜ = 0 := Measure.measure_compl_support
  have hsM : ∀ᵐ s ∂τ1, s ∈ M := ae_iff.2 hτM
  have hqM : msgLaw τ1 (3 / 4) β Mᶜ = 0 := by
    unfold msgLaw
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.bind_apply hM.compl β.1.aemeasurable, hτM]
    have : ∫⁻ s, β.1 s Mᶜ ∂τ1 = 0 := by
      rw [lintegral_eq_zero_iff (β.1.measurable_coe hM.compl)]
      filter_upwards [hsM] with s hs; exact hβM s hs
    rw [this]; simp
  have hqae : ∀ᵐ m ∂(msgLaw τ1 (3 / 4) β), m ∈ M := ae_iff.2 hqM
  have hP := hpost.2 1 A hA
  have hL : ∫ m in A, (p m).1 1 ∂(msgLaw τ1 (3 / 4) β) =
      ∫ m in A, (3 / 20 : ℝ) ∂(msgLaw τ1 (3 / 4) β) := by
    refine setIntegral_congr_ae hA ?_
    filter_upwards [hqae] with m hm hmA
    have := bo_unique _ _ _ (hbo m hm) (trs_bo σ P hT m)
    rw [this, bb1 (yc01 m), (yc_A m).1 hmA]
  rw [hL, setIntegral_const, smul_eq_mul, measureReal_def,
    msgLaw_real τ1 (3 / 4) ⟨by norm_num, by norm_num⟩ β A hA] at hP
  have hroute := adv_route σ P hT β hadv
  have hβA : ∀ᵐ s ∂τ1, (β.1 s A).toReal = (Ioi (1 / 2 : ℝ)).indicator (fun _ => (1:ℝ)) (s.1 1) := by
    have hnh : ∀ᵐ s ∂τ1, s.1 1 ≠ 1 / 2 := ae_iff.2 (by simpa using null_half)
    filter_upwards [hroute, hnh] with s hs hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hs.2 h, indicator_of_notMem (by simp only [mem_Ioi, not_lt]; linarith)]; simp
    · have : β.1 s A = 1 := (prob_compl_eq_zero_iff hA).1 (hs.1 h)
      rw [this, indicator_of_mem (by simpa using h)]; simp
  have I1 : (τ1 A).toReal = 3 / 20 := by
    have := tau_coord (Iic (3 / 20)) measurableSet_Iic
    rw [show A = {s : Belief (Fin 2) | s.1 1 ∈ Iic (3 / 20)} from rfl, this, set1,
      Real.volume_Icc]
    norm_num
  have I2 : ∫ s in A, s.1 1 ∂τ1 = 9 / 800 := by
    rw [← integral_indicator hA]
    have : A.indicator (fun s : Belief (Fin 2) => s.1 1) =
        fun s => (Iic (3 / 20 : ℝ)).indicator id (s.1 1) := by
      funext s; simp [indicator, A]
    rw [this, int_coord _ (measurable_id.indicator measurableSet_Iic),
      setIntegral_indicator measurableSet_Iic, set2, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    simp only [id, integral_id]; norm_num
  have I3 : ∫ s, (β.1 s A).toReal ∂τ1 = 1 / 2 := by
    rw [integral_congr_ae hβA, int_coord _ (measurable_const.indicator measurableSet_Ioi),
      setIntegral_indicator measurableSet_Ioi, set3]
    simp [Real.volume_Ioc]; norm_num
  have I4 : ∫ s, s.1 1 * (β.1 s A).toReal ∂τ1 = 3 / 8 := by
    have : ∀ᵐ s ∂τ1, s.1 1 * (β.1 s A).toReal = (Ioi (1 / 2 : ℝ)).indicator id (s.1 1) := by
      filter_upwards [hβA] with s hs
      rw [hs]
      by_cases h : s.1 1 ∈ Ioi (1 / 2 : ℝ)
      · rw [indicator_of_mem h, indicator_of_mem h]; simp
      · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
    rw [integral_congr_ae this, int_coord _ (measurable_id.indicator measurableSet_Ioi),
      setIntegral_indicator measurableSet_Ioi, set3,
      ← intervalIntegral.integral_of_le (by norm_num)]
    simp only [id, integral_id]; norm_num
  rw [I1, I2, I3, I4] at hP
  norm_num at hP

lemma cut_val : cutoffB (secondDeriv (binU sD)) (3 / 20) (17 / 20) = 1 / 2 := by
  unfold cutoffB
  rw [if_pos (by norm_num)]
  have e1 : ∫ x in (3 / 20 : ℝ)..(17 / 20), x * secondDeriv (binU sD) x =
      ∫ x in (3 / 20 : ℝ)..(17 / 20), x * 4 := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le (by norm_num)] at hx
    rw [V4 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have e2 : ∫ x in (3 / 20 : ℝ)..(17 / 20), secondDeriv (binU sD) x =
      ∫ x in (3 / 20 : ℝ)..(17 / 20), (4 : ℝ) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le (by norm_num)] at hx
    rw [V4 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  rw [e1, e2, intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const]
  norm_num

lemma prior_val : binPrior one = 1 / 2 := by
  simp only [binPrior, one, mul_one, integral_id]; norm_num

lemma mem_sol : ((3 / 20 : ℝ), (17 / 20 : ℝ)) ∈ {p : ℝ × ℝ | p ∈ rectD (binPrior one) ∧
    eq8 (secondDeriv (binU sD)) one (3 / 4) p.1 p.2 ∧
    eq9 (secondDeriv (binU sD)) one (3 / 4) p.1 p.2} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [prior_val]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · unfold eq8
    simp only [cut_val, one, mul_one]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const,
      intervalIntegral.integral_const, integral_id]
    norm_num
  · unfold eq9
    simp only [cut_val, one, mul_one]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const,
      intervalIntegral.integral_const, integral_id]
    norm_num

end D1
end RobustTrust


open RobustTrust in
theorem solution : ¬ (∀ (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2))) (dens : ℝ → ℝ)
    (hS : IsBinarySetting D τ dens) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1),
    ∃ lo hi : ℝ,
      (α ≤ 1 / 2 → lo = binPrior dens ∧ hi = binPrior dens) ∧
      (1 / 2 < α → α < 1 →
        {p : ℝ × ℝ | p ∈ rectD (binPrior dens) ∧ eq8 (secondDeriv (binU D)) dens α p.1 p.2 ∧
          eq9 (secondDeriv (binU D)) dens α p.1 p.2} = {(lo, hi)}) ∧
      (α = 1 → lo = 0 ∧ hi = 1) ∧
      (∃ σ : AgentStrat D, IsOptimal D τ α σ) ∧
      ∀ σ : AgentStrat D, IsOptimal D τ α σ →
        ∃ (σ' : AgentStrat D) (P : Belief (Fin 2) → Belief (Fin 2)),
          IsTRS D σ' (trustInterval lo hi) P ∧ IsRR D τ α σ' ∧ Equivalent D τ α σ σ') := by
  intro h
  obtain ⟨lo, hi, -, h2, -, ⟨σ, hσ⟩, h5⟩ :=
    h D1.sD D1.τ1 D1.one D1.setting (3 / 4) ⟨by norm_num, by norm_num⟩
  have hmem := D1.mem_sol
  rw [h2 (by norm_num) (by norm_num)] at hmem
  have hp : ((3 / 20 : ℝ), (17 / 20 : ℝ)) = (lo, hi) := hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  obtain ⟨σ', P, hT, hR, -⟩ := h5 σ hσ
  exact D1.core σ' P hT hR
