-- Prove2me | solution 1 for NullConeFocusing.gaussian_probability_of_boundary_energy
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:42:57.82406+00:00
-- url     : https://prove2.me/submissions/0fad3fac-1c50-4b52-9e7a-a8982c57e58d

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field

namespace NullConeCap
open Filter
open scoped Topology
noncomputable section

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- In the doubled finite cut (D.22), distinct reflected right labels make the
columns orthogonal even when their outgoing cap vectors overlap. -/
theorem reflected_norm (v : ι → E) (orth : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)
    (S : Finset ι) : ‖∑ i ∈ S, v i‖ ^ 2 = ∑ i ∈ S, ‖v i‖ ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hz : inner ℂ (v i) (∑ j ∈ S, v j) = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => orth i j (fun h => hi (h.symm ▸ hj))
    simp only [Finset.sum_insert hi]
    rw [@norm_add_sq ℂ, hz, ih]
    simp

/-- In the right-boundary basis the product sector is the Hilbert sum of copies
of the outgoing space. A single nonzero coordinate represents C_b e_i ⊗ e_i*. -/
def labelledColumn [DecidableEq ι] (i : ι) (y : E) : lp (fun _ : ι => E) 2 :=
  lp.single 2 i y

theorem labelled_orthogonal [DecidableEq ι] (v : ι → E) (i j : ι) (h : i ≠ j) :
    inner ℂ (labelledColumn i (v i)) (labelledColumn j (v j)) = 0 := by
  unfold labelledColumn
  rw [lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]

theorem labelled_cut_norm [DecidableEq ι] (v : ι → E) (P : Finset ι) :
    ‖∑ i ∈ P, labelledColumn i (v i)‖ ^ 2 = ∑ i ∈ P, ‖v i‖ ^ 2 := by
  rw [reflected_norm _ (labelled_orthogonal v)]
  simp only [labelledColumn, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]


end
end NullConeCap

namespace NullConeCap
open Filter MeasureTheory
open scoped Topology
noncomputable section

def areaWeight (b σ s : ℝ) := Real.exp (-s) * Real.exp (-((s - b) ^ 2 / (2 * σ ^ 2)))
def lowerWeight (S b σ : ℝ) := Real.exp (-S - (S + |b|) ^ 2 / (2 * σ ^ 2))

theorem lowerWeight_pos (S b σ : ℝ) : 0 < lowerWeight S b σ := Real.exp_pos _

theorem area_weight_bounds {S b σ s : ℝ} (hs : s ∈ Set.Icc 0 S) (hσ : 0 < σ) :
    lowerWeight S b σ ≤ areaWeight b σ s ∧ areaWeight b σ s ≤ 1 := by
  obtain ⟨h0, hS⟩ := hs
  have hd : 0 < 2 * σ ^ 2 := by positivity
  have hsquare : (s-b) ^ 2 ≤ (S+|b|) ^ 2 :=
    sq_le_sq' (by linarith [le_abs_self b]) (by linarith [neg_abs_le b])
  have hdiv := div_le_div_of_nonneg_right hsquare hd.le
  unfold lowerWeight areaWeight
  rw [← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr
    exact sub_le_sub (neg_le_neg hS) hdiv
  · apply Real.exp_le_one_iff.mpr
    exact add_nonpos (neg_nonpos.mpr h0) (neg_nonpos.mpr (div_nonneg (sq_nonneg (s-b)) hd.le))

/-- A normalized state can have any spectral probability measure on the clock
window. No area eigenbasis or discrete spectrum is used. -/
theorem spectral_weight_bounds {S b σ : ℝ} (hσ : 0 < σ)
    (μ : Measure (Set.Icc (0 : ℝ) S)) [IsProbabilityMeasure μ] :
    lowerWeight S b σ ≤ ∫ s, areaWeight b σ s.1 ∂μ ∧
      (∫ s, areaWeight b σ s.1 ∂μ) ≤ 1 := by
  let g : Set.Icc (0 : ℝ) S → ℝ := fun s => areaWeight b σ s.1
  have bounds (s : Set.Icc (0 : ℝ) S) := area_weight_bounds (b := b) s.2 hσ
  have continuous_g : Continuous g := by unfold g areaWeight; fun_prop
  have integrable_g : Integrable g μ := (integrable_const (1 : ℝ)).mono'
    continuous_g.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((lowerWeight_pos S b σ).le.trans (bounds s).1)]
      exact (bounds s).2)
  constructor
  · simpa using integral_mono (μ := μ) (integrable_const (lowerWeight S b σ))
      integrable_g (fun s => (bounds s).1)
  · simpa using integral_mono (μ := μ) integrable_g (integrable_const (1 : ℝ))
      (fun s => (bounds s).2)


end
end NullConeCap

namespace NullConeSewing
open Filter MeasureTheory NullConeCap
open scoped Topology
noncomputable section

variable {κ ι E : Type*} {F : Filter κ}

variable [NormedAddCommGroup E]

/-- In the right-labelled model of the doubled state, a coordinate probe
reads the original cap column on precisely the cuts containing its label. -/
theorem selected_column [DecidableEq ι] (v : ι → E) (P : Finset ι) (i : ι) :
    (∑ j ∈ P, labelledColumn j (v j)) i = if i ∈ P then v i else 0 := by
  simp only [labelledColumn, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]


end
end NullConeSewing

namespace NullConeRegulator
open Filter NullConeCap
open scoped Topology
noncomputable section

variable {ι H K : Type*} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def labels (seed : ι) (F : Finset ι) : Finset ι := insert seed F

def doubled (v : ι → K) (seed : ι) (F : Finset ι) : lp (fun _ : ι => K) 2 :=
  ∑ i ∈ labels seed F, labelledColumn i (v i)

def probability (v : ι → K) (seed : ι) (F : Finset ι) : ℝ :=
  ‖doubled v seed F seed‖ ^ 2 / ‖doubled v seed F‖ ^ 2

/-- This is the Born probability for the right projector, including all
off-diagonal outgoing overlaps through the doubled-state representation. -/
theorem probability_eq (v : ι → K) (seed : ι) (F : Finset ι) :
    probability v seed F = ‖v seed‖^2 / ∑ i ∈ labels seed F, ‖v i‖^2 := by
  unfold probability doubled
  have mem : seed ∈ labels seed F := Finset.mem_insert_self _ _
  rw [NullConeSewing.selected_column, if_pos mem, labelled_cut_norm]

theorem probability_bounds (v : ι → K) (seed : ι) {m : ℝ} (hm : 0 < m)
    (floor : ∀ i, m ≤ ‖v i‖^2) (ceiling : ∀ i, ‖v i‖^2 ≤ 1) (F : Finset ι) :
    ‖v seed‖^2 / (labels seed F).card ≤ probability v seed F ∧
    probability v seed F ≤ ‖v seed‖^2 / (m * (labels seed F).card) := by
  have card : 0 < ((labels seed F).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨seed, Finset.mem_insert_self _ _⟩
  have lo : m * ((labels seed F).card : ℝ) ≤ ∑ i ∈ labels seed F, ‖v i‖^2 := by
    simpa [mul_comm] using Finset.sum_le_sum (s := labels seed F) (fun i _ => floor i)
  have hi : (∑ i ∈ labels seed F, ‖v i‖^2) ≤ ((labels seed F).card : ℝ) := by
    simpa using Finset.sum_le_sum (s := labels seed F) (fun i _ => ceiling i)
  rw [probability_eq]
  exact ⟨div_le_div_of_nonneg_left (sq_nonneg _) ((mul_pos hm card).trans_le lo) hi,
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hm card) lo⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A finite list of mode amplitudes separates all physical states if every
physical vector has uniformly subunit squared mass in the discarded modes.
The high-mode cost bound only needs to hold on the physical subspace. -/
theorem finite_readout_injective (low : H →ₗ[ℂ] V) (tail : H → ℝ) {Q Λ : ℝ}
    (gap : Q < Λ) (split : ∀ x, ‖x‖^2 = ‖low x‖^2 + tail x)
    (cost : ∀ x, Λ * tail x ≤ Q * ‖x‖^2) : Function.Injective low := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hxnorm := split x
  rw [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hxnorm
  have hcost := cost x
  rw [← hxnorm] at hcost
  by_contra hn
  exact (not_le.mpr (mul_lt_mul_of_pos_right gap (sq_pos_of_pos (norm_pos_iff.mpr hn)))) hcost

/-- A cutoff-independent lower bound in terms of the dimension of the
retained *kinematic* modes, without assigning the physical dimension first. -/
theorem probability_of_focusing_bound (b : HilbertBasis ι ℂ H) (C : H →L[ℂ] K)
    [FiniteDimensional ℂ V] (low : H →ₗ[ℂ] V) (tail : H → ℝ) {Q Λ m : ℝ} (gap : Q < Λ)
    (split : ∀ x, ‖x‖^2 = ‖low x‖^2 + tail x) (cost : ∀ x, Λ * tail x ≤ Q * ‖x‖^2)
    (hm : 0 < m) (floor : ∀ i, m ≤ ‖C (b i)‖^2) (ceiling : ∀ i, ‖C (b i)‖^2 ≤ 1)
    (seed : ι) (F : Finset ι) :
    0 < ‖C (b seed)‖^2 / Module.finrank ℂ V ∧
    ‖C (b seed)‖^2 / Module.finrank ℂ V ≤ probability (fun i => C (b i)) seed F := by
  have inj := finite_readout_injective low tail gap split cost
  let : FiniteDimensional ℂ H := FiniteDimensional.of_injective low inj
  let P := labels seed F
  have li := b.orthonormal.linearIndependent.comp (fun i : P => (i:ι)) Subtype.val_injective
  have bound : P.card ≤ Module.finrank ℂ V := by
    have h := li.fintype_card_le_finrank
    rw [Fintype.card_coe] at h
    exact h.trans (LinearMap.finrank_le_finrank_of_injective inj)
  have card : 0 < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨seed, Finset.mem_insert_self _ _⟩
  have dim : (P.card : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast bound
  exact ⟨div_pos (hm.trans_le (floor seed)) (card.trans_le dim),
    (div_le_div_of_nonneg_left (sq_nonneg _) card dim).trans
    (probability_bounds (fun i => C (b i)) seed hm floor ceiling F).1⟩

/-- One finite readout tested on the dense span of source-prepared vectors
suffices. The squared-norm inequality on that span is an inequality of open
Gram matrices for every finite linear combination of the preparations. -/
theorem gaussian_regulator_from_open_readout (b : HilbertBasis ι ℂ H) (C : H →L[ℂ] K)
    [FiniteDimensional ℂ V] (low : H →L[ℂ] V) {D : Set H} (dense : Dense D)
    {c : ℝ} (hc : 0 < c) (measured : ∀ x ∈ D, c * ‖x‖^2 ≤ ‖low x‖^2)
    {S s₀ σ : ℝ} (hσ : 0 < σ) (μ : ι → MeasureTheory.Measure (Set.Icc (0:ℝ) S))
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    (weights : ∀ i, ‖C (b i)‖^2 = ∫ s, areaWeight s₀ σ s.1 ∂(μ i))
    (seed : ι) (F : Finset ι) :
    0 < ‖C (b seed)‖^2 / Module.finrank ℂ V ∧
    ‖C (b seed)‖^2 / Module.finrank ℂ V ≤ probability (fun i => C (b i)) seed F := by
  have closed : IsClosed {x : H | c * ‖x‖^2 ≤ ‖low x‖^2} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2)) (low.continuous.norm.pow 2)
  have onAll (x : H) : c * ‖x‖^2 ≤ ‖low x‖^2 := dense.induction measured closed x
  apply probability_of_focusing_bound b C low.toLinearMap (fun x => ‖x‖^2 - ‖low x‖^2)
    (Q := 1-c) (Λ := 1) (m := lowerWeight S s₀ σ) (by linarith)
  · intro x
    change ‖x‖^2 = ‖low x‖^2 + (‖x‖^2 - ‖low x‖^2)
    ring
  · intro x
    nlinarith [onAll x]
  · exact lowerWeight_pos S s₀ σ
  · intro i
    rw [weights]
    exact (spectral_weight_bounds hσ (μ i)).1
  · intro i
    rw [weights]
    exact (spectral_weight_bounds hσ (μ i)).2

end
end NullConeRegulator


namespace NullConeFocusing
open Filter
open scoped Topology
noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- A first-moment bound for boundary frequencies bounds the total mass
outside a finite sublevel even when there are infinitely many coefficients. -/
theorem finite_energy_readings {I : Type*} (S : Finset I) (w rate : I → ℝ)
    {W E Λ : ℝ} (positive : ∀ i, 0 ≤ w i) (mass : HasSum w W) (hΛ : 0 < Λ)
    (cost : ∀ T : Finset I, ∑ i ∈ T, rate i * w i ≤ E)
    (outside : ∀ i ∉ S, Λ ≤ rate i) :
    W - E/Λ ≤ ∑ i ∈ S, w i := by
  classical
  have limit : W ≤ ∑ i ∈ S, w i + E/Λ := by
    apply le_of_tendsto mass
    filter_upwards [eventually_ge_atTop S] with T hT
    have tail : Λ * ∑ i ∈ T \ S, w i ≤ E := calc
      _ = ∑ i ∈ T \ S, Λ * w i := Finset.mul_sum ..
      _ ≤ ∑ i ∈ T \ S, rate i * w i := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (outside i (Finset.mem_sdiff.mp hi).2) (positive i)
      _ ≤ E := cost _
    have ht := (le_div_iff₀ hΛ).2 (by simpa [mul_comm] using tail)
    have split := Finset.sum_sdiff (f := w) hT
    linarith
  linarith

variable {I : Type*}

/-- Read the retained boundary and radiative coefficients as a single vector
of scalar amplitudes, with their actual squared-norm sum. -/
def readings (S : Finset I) (A : I → H →L[ℂ] ℂ) : H →L[ℂ] EuclideanSpace ℂ S :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : S => A i.val)

theorem readings_norm (S : Finset I) (A : I → H →L[ℂ] ℂ) (x : H) :
    ‖readings S A x‖^2 = ∑ i ∈ S, ‖A i x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_coe_sort S (fun i => ‖A i x‖^2)

/-- A global open boundary energy estimate yields a fixed finite readout.
The data and the cutoff are the same for every vector in the prepared span. -/
theorem uniform_readout_of_boundary_energy (S : Finset I) (A : I → H →L[ℂ] ℂ)
    (costs : I → ℝ) (prepared : Set H) (dense : Dense prepared)
    {a E Λ : ℝ} (hΛ : 0 < Λ) (gap : E / Λ < a) (outside : ∀ i ∉ S, Λ ≤ costs i)
    (physical : ∀ x ∈ prepared, ∃ W : ℝ, HasSum (fun i => ‖A i x‖^2) W ∧
      a * ‖x‖^2 ≤ W ∧ ∀ T : Finset I, ∑ i ∈ T, costs i * ‖A i x‖^2 ≤ E * ‖x‖^2) :
    0 < a - E / Λ ∧ ∀ x : H, (a - E/Λ) * ‖x‖^2 ≤ ‖readings S A x‖^2 := by
  refine ⟨sub_pos.mpr gap, fun x => dense.induction ?_ ?_ x⟩
  · intro y hy
    obtain ⟨W, total, lower, cost⟩ := physical y hy
    have bound := finite_energy_readings S (fun i => ‖A i y‖^2) costs
      (fun i => sq_nonneg _) total hΛ cost outside
    rw [readings_norm]
    calc
      (a - E/Λ) * ‖y‖^2 = a * ‖y‖^2 - (E*‖y‖^2)/Λ := by ring
      _ ≤ W - (E*‖y‖^2)/Λ := sub_le_sub_right lower _
      _ ≤ _ := bound
  · exact isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      ((readings S A).continuous.norm.pow 2)

/-- The same finite set supplies a probability bound on the actual Gaussian
boundary cuts under the open boundary-coefficient estimate. -/
theorem checked_gaussian_probability_of_boundary_energy {J K : Type*} [DecidableEq J]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (b : HilbertBasis J ℂ H) (C : H →L[ℂ] K)
    (S : Finset I) (A : I → H →L[ℂ] ℂ) (costs : I → ℝ)
    (prepared : Set H) (dense : Dense prepared) {a E Λ : ℝ} (hΛ : 0 < Λ) (gap : E / Λ < a)
    (outside : ∀ i ∉ S, Λ ≤ costs i)
    (physical : ∀ x ∈ prepared, ∃ W : ℝ, HasSum (fun i => ‖A i x‖^2) W ∧
      a * ‖x‖^2 ≤ W ∧ ∀ T : Finset I, ∑ i ∈ T, costs i * ‖A i x‖^2 ≤ E * ‖x‖^2)
    {sMax center σ : ℝ} (hσ : 0 < σ) (μ : J → MeasureTheory.Measure (Set.Icc (0:ℝ) sMax))
    [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (weights : ∀ j, ‖C (b j)‖^2 = ∫ s, NullConeCap.areaWeight center σ s.1 ∂(μ j))
    (seed : J) (cut : Finset J) :
    0 < ‖C (b seed)‖^2 / S.card ∧ ‖C (b seed)‖^2 / S.card ≤
      NullConeRegulator.probability (fun j => C (b j)) seed cut := by
  obtain ⟨positive, lower⟩ := uniform_readout_of_boundary_energy S A costs prepared dense
    hΛ gap outside physical
  have bound := NullConeRegulator.gaussian_regulator_from_open_readout b C (readings S A)
    dense positive (fun x _ => lower x) hσ μ weights seed cut
  simpa using bound

end
end NullConeFocusing



theorem solution {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {J K : Type*} [DecidableEq J]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (b : HilbertBasis J ℂ H) (C : H →L[ℂ] K)
    (S : Finset I) (A : I → H →L[ℂ] ℂ) (costs : I → ℝ)
    (prepared : Set H) (dense : Dense prepared) {a E Λ : ℝ} (hΛ : 0 < Λ) (gap : E / Λ < a)
    (outside : ∀ i ∉ S, Λ ≤ costs i)
    (physical : ∀ x ∈ prepared, ∃ W : ℝ, HasSum (fun i => ‖A i x‖^2) W ∧
      a * ‖x‖^2 ≤ W ∧ ∀ T : Finset I, ∑ i ∈ T, costs i * ‖A i x‖^2 ≤ E * ‖x‖^2)
    {sMax center σ : ℝ} (hσ : 0 < σ) (μ : J → MeasureTheory.Measure (Set.Icc (0:ℝ) sMax))
    [∀ j, MeasureTheory.IsProbabilityMeasure (μ j)]
    (weights : ∀ j, ‖C (b j)‖^2 = ∫ s, Real.exp (-s.1) * Real.exp (-((s.1 - center)^2 / (2 * σ^2))) ∂(μ j))
    (seed : J) (cut : Finset J) :
    0 < ‖C (b seed)‖^2 / S.card ∧ ‖C (b seed)‖^2 / S.card ≤
      ‖C (b seed)‖^2 / (∑ j ∈ insert seed cut, ‖C (b j)‖^2) := by
  simpa only [NullConeRegulator.probability_eq, NullConeRegulator.labels, NullConeCap.areaWeight] using
    (NullConeFocusing.checked_gaussian_probability_of_boundary_energy b C S A costs prepared dense hΛ gap outside physical hσ μ weights seed cut)
