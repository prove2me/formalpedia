-- Prove2me | solution 1 for ReputationExit.connected_nash_single_short_run_player
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:24:47.728756+00:00
-- url     : https://prove2.me/submissions/0993de4c-9577-477d-b1e2-ce52df77ef2c

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

set_option autoImplicit false



namespace ReputationExit.SPCAux

open MeasureTheory Filter Topology Set BoundedContinuousFunction

noncomputable section

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]

def cl (t : ℝ) : ℝ := max 0 (min t 1)

lemma cl_nonneg (t : ℝ) : 0 ≤ cl t := le_max_left _ _
lemma cl_le_one (t : ℝ) : cl t ≤ 1 := max_le zero_le_one (min_le_right _ _)
lemma cl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)

/-- `(1-t) μ + t ν` as a probability measure. -/
def mixM (t : ℝ) (μ ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (1 - cl t) • (μ : Measure X) + ENNReal.ofReal (cl t) • (ν : Measure X), by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [cl_le_one t]) (cl_nonneg t)]
    simp⟩

lemma mixM_coe (t : ℝ) (μ ν : ProbabilityMeasure X) :
    (mixM t μ ν : Measure X) =
      ENNReal.ofReal (1 - cl t) • (μ : Measure X) + ENNReal.ofReal (cl t) • (ν : Measure X) := rfl

lemma mixM_zero (μ ν : ProbabilityMeasure X) : mixM 0 μ ν = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  show (mixM 0 μ ν : Measure X) = μ
  rw [mixM_coe]
  have : cl 0 = 0 := by simp [cl]
  simp [this]

lemma mixM_one (μ ν : ProbabilityMeasure X) : mixM 1 μ ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  show (mixM 1 μ ν : Measure X) = ν
  rw [mixM_coe]
  have : cl 1 = 1 := by simp [cl]
  simp [this]

lemma integral_mixM (t : ℝ) (μ ν : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(mixM t μ ν : Measure X) =
      (1 - cl t) * ∫ x, f x ∂(μ : Measure X) + cl t * ∫ x, f x ∂(ν : Measure X) := by
  rw [mixM_coe, integral_add_measure, integral_smul_measure, integral_smul_measure]
  · rw [ENNReal.toReal_ofReal (by linarith [cl_le_one t]), ENNReal.toReal_ofReal (cl_nonneg t)]
    rfl
  · exact (f.integrable _).smul_measure ENNReal.ofReal_ne_top
  · exact (f.integrable _).smul_measure ENNReal.ofReal_ne_top

lemma mixM_cont (μ ν : ProbabilityMeasure X) : Continuous (fun t => mixM t μ ν) := by
  rw [continuous_iff_continuousAt]
  intro t0
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  have hc : Continuous (fun t : ℝ => (1 - cl t) * ∫ x, f x ∂(μ : Measure X) +
      cl t * ∫ x, f x ∂(ν : Measure X)) :=
    ((continuous_const.sub cl_cont).mul continuous_const).add (cl_cont.mul continuous_const)
  have := hc.continuousAt (x := t0)
  simpa only [ContinuousAt, integral_mixM] using this

lemma support_mixM (t : ℝ) (μ ν : ProbabilityMeasure X) :
    (mixM t μ ν : Measure X).support ⊆ (μ : Measure X).support ∪ (ν : Measure X).support := by
  rw [mixM_coe, Measure.support_add]
  exact union_subset_union
    (Measure.AbsolutelyContinuous.support_mono (Measure.AbsolutelyContinuous.rfl.smul_left _))
    (Measure.AbsolutelyContinuous.support_mono (Measure.AbsolutelyContinuous.rfl.smul_left _))

section Nash

variable {A : Fin 1 → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
  [∀ i, TopologicalSpace (A i)] [∀ i, OpensMeasurableSpace (A i)]

lemma dev_indep (G : StageGame 1 A Y) (i : Fin 1) (α α' : MixedProfile A) (γ : PMF G.C)
    (b : A i) : G.devPayoff i α γ b = G.devPayoff i α' γ b := by
  haveI : ∀ j, Nonempty (A j) := fun j => ProbabilityMeasure.nonempty (α j)
  have key : ∀ a a' : (∀ j, A j), Function.update a i b = Function.update a' i b := by
    intro a a'; funext j
    have : j = i := Subsingleton.elim j i
    subst this; simp
  let a0 : ∀ j, A j := fun j => Classical.arbitrary _
  unfold StageGame.devPayoff
  congr 1; funext c; congr 1
  have hf : (fun a => G.u i (Function.update a i b) c) = fun _ => G.u i (Function.update a0 i b) c := by
    funext a; rw [key a a0]
  rw [hf, integral_const, integral_const]
  simp [profileMeasure]

theorem nash_preconnected (G : StageGame 1 A Y) (γ : PMF G.C) : IsPreconnected (G.nash γ) := by
  apply isPreconnected_of_forall_pair
  intro α hα α' hα'
  refine ⟨(fun t : ℝ => fun i => mixM t (α i) (α' i)) '' Icc 0 1, ?_,
    ⟨0, ⟨le_rfl, zero_le_one⟩, by funext i; exact mixM_zero _ _⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, by funext i; exact mixM_one _ _⟩,
    isPreconnected_Icc.image _ (Continuous.continuousOn (continuous_pi fun i => mixM_cont _ _))⟩
  rintro _ ⟨t, -, rfl⟩
  intro i x hx
  have hx' := support_mixM t (α i) (α' i) hx
  intro b'
  rw [dev_indep G i _ α γ b', dev_indep G i _ α γ x]
  rcases hx' with h | h
  · exact hα i h b'
  · have := hα' i h b'
    rwa [dev_indep G i α' α, dev_indep G i α' α] at this

theorem single_main (G : StageGame 1 A Y) (cstar : G.C) : G.ConnectedNash cstar :=
  fun _ _ => nash_preconnected G _

end Nash

end

end ReputationExit.SPCAux


open Set ReputationExit in
theorem solution {A : Fin 1 → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, OpensMeasurableSpace (A i)]
    (G : StageGame 1 A Y) (cstar : G.C) :
    (∀ γ : PMF G.C, IsPreconnected (G.nash γ)) ∧ G.ConnectedNash cstar :=
  ⟨fun γ => ReputationExit.SPCAux.nash_preconnected G γ, ReputationExit.SPCAux.single_main G cstar⟩
