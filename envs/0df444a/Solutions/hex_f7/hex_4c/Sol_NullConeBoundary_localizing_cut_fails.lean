-- Prove2me | solution 1 for NullConeBoundary.localizing_cut_fails
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:24:29.256263+00:00
-- url     : https://prove2.me/submissions/3e7bd004-7796-44eb-99f0-e2a54e4cd216

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped Topology


namespace NullConeBoundary
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def normalized (q : H) : H := (‖q‖⁻¹ : ℂ) • q
def score (e q : H) : ℝ := ‖inner ℂ e q‖^2

theorem unit_of_nonzero {q : H} (hq : q ≠ 0) : ‖normalized q‖ = 1 :=
  norm_smul_inv_norm hq

theorem active_cap_probe (A : H →ₗ[ℂ] H) {q : H} (active : q ≠ 0) {m : ℝ} (hm : 0 < m)
    (floor : m*‖q‖^2 ≤ ‖A q‖^2) : ‖normalized (A q)‖ = 1 := by
  apply unit_of_nonzero
  intro vanishes
  have positive := mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr active))
  simpa [vanishes] using positive.trans_le floor

theorem norm_at_most_one (q : H) : ‖normalized q‖ ≤ 1 := by
  by_cases h : q = 0
  · simp [normalized, h]
  · exact (unit_of_nonzero h).le

/-- The clock projection in Eq. (5.20) preserves the incoming sharp area. -/
theorem projected_area_seed (S P : H →ₗ[ℂ] H) (commute : ∀ x, S (P x) = P (S x))
    {Ω : H} {t : ℝ} (eigen : S Ω = (t : ℂ) • Ω) (active : P Ω ≠ 0) :
    ‖normalized (P Ω)‖ = 1 ∧ S (normalized (P Ω)) = (t : ℂ) • normalized (P Ω) := by
  refine ⟨unit_of_nonzero active, ?_⟩
  unfold normalized
  rw [map_smul, commute, eigen, map_smul, smul_comm]

theorem normalized_score (e q : H) : score e (normalized q) = score e q / ‖q‖^2 := by
  simp [score, normalized, inner_smul_right, div_eq_mul_inv]
  ring

/-- An open cap pulled back from the outgoing state η. The numerator is
the squared mixed amplitude, involving no closed trace. -/
theorem open_cap_score {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace H] [CompleteSpace K] (C : H →L[ℂ] K) (η : K) (e : H) :
    score e (normalized (C.adjoint η)) = score (C e) η / ‖C.adjoint η‖^2 := by
  rw [normalized_score]
  simp only [score, ContinuousLinearMap.adjoint_inner_right]

theorem normalized_positive_ray {ψ : H} (unit : ‖ψ‖ = 1) {a : ℝ} (ha : 0 < a) :
    normalized ((a : ℂ) • ψ) = ψ := by
  unfold normalized
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, unit, mul_one, smul_smul]
  simp [ha.ne']

/-- In the cap's polar decomposition C = U A, A is the positive Gaussian
half-weight. Filtering an insertion u through an area window E before
applying A gives this explicit squared open overlap at a sharp-area seed. -/
theorem window_probe_score (A E : H →ₗ[ℂ] H) (hA : A.IsSymmetric) (hE : E.IsSymmetric)
    (u ψ : H) {a : ℝ} (eigen : A ψ = (a : ℂ) • ψ)
    (hits : Prop) [Decidable hits] (window : E ψ = if hits then ψ else 0) :
    score ψ (normalized (A (E u))) =
      if hits then a^2 * score ψ u / ‖A (E u)‖^2 else 0 := by
  rw [normalized_score]
  have transfer : inner ℂ ψ (A (E u)) = (a : ℂ) * inner ℂ (E ψ) u := by
    rw [← hA ψ (E u), eigen, inner_smul_left, ← hE ψ u]
    simp
  by_cases h : hits
  · simp only [if_pos h] at window ⊢
    simp [score, transfer, window, mul_pow, sq_abs]
  · simp only [if_neg h] at window ⊢
    simp [score, transfer, window]

/-- An approximate area eigenvector centered at s can overlap an exact
area t only in proportion to its residual or to inverse area separation. -/
theorem residual_bounds_overlap (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (s : ℝ) (v : H) :
    |t-s| * ‖inner ℂ ψ v‖ ≤ ‖S v - (s : ℂ) • v‖ := by
  have identity : inner ℂ ψ (S v - (s : ℂ) • v) =
      ((t-s : ℝ) : ℂ) * inner ℂ ψ v := by
    rw [inner_sub_right, ← symm ψ v, eigen, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  have bound := norm_inner_le_norm (𝕜 := ℂ) ψ (S v - (s : ℂ) • v)
  rw [identity, norm_mul, Complex.norm_real, Real.norm_eq_abs, unit, one_mul] at bound
  exact bound

theorem sharp_orthogonal (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    {s : ℝ} (apart : s ≠ t) {v : H} (sharp : S v = (s : ℂ) • v) :
    score ψ v = 0 := by
  have h := residual_bounds_overlap S symm unit eigen s v
  rw [sharp, sub_self, norm_zero] at h
  have pos := abs_pos.mpr (sub_ne_zero.mpr apart.symm)
  have hz := nonpos_of_mul_nonpos_right h pos
  simp [score, le_antisymm hz (norm_nonneg _)]

end
end NullConeBoundary
namespace NullConeBoundary
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem regular_area_ae_ne {π : Measure Y} {area : Y → ℝ} (harea : Measurable area)
    (regular : π.map area ≪ volume) (t : ℝ) : ∀ᵐ y ∂π, area y ≠ t := by
  have null : π (area ⁻¹' {t}) = 0 := by
    rw [← Measure.map_apply harea (measurableSet_singleton t)]
    exact regular (measure_singleton _)
  have away : ∀ᵐ y ∂π, y ∉ area ⁻¹' ({t} : Set ℝ) := compl_mem_ae_iff.mpr null
  simpa only [mem_preimage, mem_singleton_iff] using away

/-- Includes the normalized D.48–D.49 marginal with density e^s d(s)/M. -/
theorem weighted_area_ae_ne {π : Measure Y} {area : Y → ℝ} (harea : Measurable area)
    (density : ℝ → ENNReal) (law : π.map area = volume.withDensity density) (t : ℝ) :
    ∀ᵐ y ∂π, area y ≠ t := by
  apply regular_area_ae_ne harea _ t
  rw [law]
  exact withDensity_absolutelyContinuous _ _

/-- Sharp channels integrated against an atomless area marginal give zero
overlap with a fixed sharp area, even granting a physical vector per label. -/
theorem sharp_overlap_zero {π : Measure Y} {area : Y → ℝ} {t : ℝ}
    (noAtom : ∀ᵐ y ∂π, area y ≠ t)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H} (unit : ‖ψ‖ = 1)
    (eigen : S ψ = (t : ℂ) • ψ) (v : Y → H)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y) :
    (∫ y, score ψ (v y) ∂π) = 0 := by
  have vanish : (fun y => score ψ (v y)) =ᵐ[π] (fun _ => (0 : ℝ)) := by
    filter_upwards [noAtom, sharp] with y apart hv
    exact sharp_orthogonal S symm unit eigen apart hv
  simpa using integral_congr_ae vanish

/-- A modified measure would have to put actual mass on the seed's area. -/
theorem sharp_overlap_le_atom {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (v : Y → H) (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (sharp : ∀ᵐ y ∂π, S (v y) = (area y : ℂ) • v y)
    (intQ : Integrable (fun y => score ψ (v y)) π) :
    (∫ y, score ψ (v y) ∂π) ≤ π.real (area ⁻¹' {t}) := by
  have hm := meas (measurableSet_singleton t)
  rw [← integral_indicator_one hm]
  apply integral_mono_ae intQ ((integrable_const (1 : ℝ)).indicator hm)
  filter_upwards [normBound, sharp] with y hy hs
  by_cases heq : area y = t
  · have hh := norm_inner_le_norm (𝕜 := ℂ) ψ (v y)
    rw [unit, one_mul] at hh
    have bound := pow_le_pow_left₀ (norm_nonneg _) (hh.trans hy) 2
    simpa [score, heq] using bound
  · simp [heq, sharp_orthogonal S symm unit eigen heq hs]

def band (area : Y → ℝ) (t r : ℝ) : Set Y := {y | |t-area y| ≤ r}

theorem band_measurable {area : Y → ℝ} (harea : Measurable area) (t r : ℝ) :
    MeasurableSet (band area t r) :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub harea)) measurable_const

/-- Finite measures with no atom at the seed place arbitrarily little mass
on a sufficiently narrow positive-width band about it. -/
theorem small_band {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) {t : ℝ} (noAtom : ∀ᵐ y ∂π, area y ≠ t)
    {b : ℝ} (hb : 0 < b) : ∃ r : ℝ, 0 < r ∧ π.real (band area t r) < b := by
  let r (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  let f (n : ℕ) := (band area t (r n)).indicator (fun _ => (1 : ℝ))
  have dec : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have conv : Tendsto (fun n => ∫ y, f n y ∂π) atTop (𝓝 (∫ _ : Y, (0 : ℝ) ∂π)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (measurable_const.indicator (band_measurable meas t (r n))).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun y => by
        by_cases hy : y ∈ band area t (r n) <;> simp [f, hy]
    · filter_upwards [noAtom] with y hy
      have near := dec.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr hy.symm))
      apply tendsto_const_nhds.congr'
      filter_upwards [near] with n hn
      have out : y ∉ band area t (r n) := not_le.mpr hn
      simp [f, out]
  have hlim : Tendsto (fun n => π.real (band area t (r n))) atTop (𝓝 0) := by
    simpa [f, integral_indicator_const, band_measurable meas] using conv
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hb).exists
  exact ⟨r n, by dsimp [r]; positivity, hn⟩

/-- Quantitative test for packets having small mean square area residual.
The proof separates a small area band from its complement. -/
theorem packet_overlap_bound {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H}
    (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (v : Y → H) (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (intQ : Integrable (fun y => score ψ (v y)) π)
    (intE : Integrable (fun y => ‖S (v y) - (area y : ℂ) • v y‖^2) π)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, score ψ (v y) ∂π) ≤ π.real (band area t r) +
      (∫ y, ‖S (v y) - (area y : ℂ) • v y‖^2 ∂π) / r^2 := by
  let f := (band area t r).indicator (fun _ => (1 : ℝ))
  let err (y : Y) := ‖S (v y) - (area y : ℂ) • v y‖^2
  have intF : Integrable f π := (integrable_const _).indicator (band_measurable meas t r)
  have intG : Integrable (fun y => err y / r^2) π := intE.div_const _
  have h : ∀ᵐ y ∂π, score ψ (v y) ≤ f y + err y / r^2 := by
    filter_upwards [normBound] with y normY
    by_cases hy : y ∈ band area t r
    · have h1 := norm_inner_le_norm (𝕜 := ℂ) ψ (v y)
      rw [unit, one_mul] at h1
      have below := h1.trans normY
      have err0 : 0 ≤ err y / r^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      simp [f, hy, score]
      nlinarith only [err0, mul_nonneg (sub_nonneg.mpr below) (by positivity : 0 ≤ 1 + ‖inner ℂ ψ (v y)‖)]
    · have away : r < |t - area y| := lt_of_not_ge hy
      have h1 := (mul_le_mul_of_nonneg_right away.le (norm_nonneg _)).trans
        (residual_bounds_overlap S symm unit eigen (area y) (v y))
      have square := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg _)) h1 2
      simp only [f, indicator_of_notMem hy, zero_add]
      apply (le_div_iff₀ (sq_pos_of_pos hr)).2
      simpa [score, err, mul_pow, mul_comm] using square
  calc (∫ y, score ψ (v y) ∂π) ≤ ∫ y, f y + err y / r^2 ∂π :=
         integral_mono_ae intQ (intF.add intG) h
       _ = _ := by
         rw [integral_add intF intG, integral_div, integral_indicator_const 1 (band_measurable meas t r)]
         simp [err]

/-- Any collection passing the one-seed comparison must keep a positive
amount of mean-square spread in area. The radius is chosen before the
packets, so the same lower bound applies separately at every cutoff. -/
theorem spread_required {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ}
    (meas : Measurable area) (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric)
    {ψ : H} (unit : ‖ψ‖ = 1) {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ)
    (noAtom : ∀ᵐ y ∂π, area y ≠ t) {B ε g : ℝ} (hB : 0 < B) (he : ε < g) :
    ∃ r : ℝ, 0 < r ∧ ∀ (v : Y → H), (∀ᵐ y ∂π, ‖v y‖ ≤ 1) →
      Integrable (fun y => score ψ (v y)) π →
      Integrable (fun y => ‖S (v y) - (area y : ℂ) • v y‖^2) π →
      g ≤ B*(∫ y, score ψ (v y) ∂π)+ε →
      r^2*((g-ε)/(2*B)) ≤ ∫ y, ‖S (v y) - (area y : ℂ) • v y‖^2 ∂π := by
  let gap := (g-ε)/(2*B)
  have gap_pos : 0 < gap := div_pos (sub_pos.mpr he) (by positivity)
  obtain ⟨r, hr, tiny⟩ := small_band meas noAtom gap_pos
  refine ⟨r, hr, ?_⟩
  intro v hv intQ intE compare
  have minQ : (g-ε)/B ≤ ∫ y, score ψ (v y) ∂π := (div_le_iff₀ hB).2 (by linarith)
  have twice : 2*gap = (g-ε)/B := by dsimp [gap]; ring
  have upper := packet_overlap_bound meas S symm unit eigen v hv intQ intE hr
  have lower : gap ≤ (∫ y, ‖S (v y) - (area y : ℂ) • v y‖^2 ∂π)/r^2 := by
    linarith only [twice, tiny, upper, minQ]
  change r^2*gap ≤ _
  rw [mul_comm (r^2) gap]
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mp lower

/-- Uniformly normalized packets that sharpen in area lose the exact seed.
The cutoff may vary over any filter. -/
theorem localizing_packets_lose_seed {κ : Type*} {F : Filter κ}
    {π : Measure Y} [IsFiniteMeasure π] {area : Y → ℝ} (meas : Measurable area)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H} (unit : ‖ψ‖ = 1)
    {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ) (noAtom : ∀ᵐ y ∂π, area y ≠ t)
    (v : κ → Y → H) (normBound : ∀ k, ∀ᵐ y ∂π, ‖v k y‖ ≤ 1)
    (intQ : ∀ k, Integrable (fun y => score ψ (v k y)) π)
    (intE : ∀ k, Integrable (fun y => ‖S (v k y) - (area y : ℂ) • v k y‖^2) π)
    (localizes : Tendsto (fun k => ∫ y, ‖S (v k y) - (area y : ℂ) • v k y‖^2 ∂π) F (𝓝 0)) :
    Tendsto (fun k => ∫ y, score ψ (v k y) ∂π) F (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun k => ha.trans_le
      (integral_nonneg fun _ => sq_nonneg _)
  · intro b hb
    obtain ⟨r, hr, tiny⟩ := small_band meas noAtom (half_pos hb)
    have hlim := (localizes.div_const (r^2)).eventually_lt_const
      (by simpa using half_pos hb : 0 / r^2 < b/2)
    filter_upwards [hlim] with k hk
    have h := packet_overlap_bound meas S symm unit eigen (v k) (normBound k) (intQ k) (intE k) hr
    linarith

end
end NullConeBoundary

namespace NullConeBoundary
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem moving_seed_bound {π : Measure Y} [IsProbabilityMeasure π] (e ψ : H) (v : Y → H)
    (normBound : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (intE : Integrable (fun y => score e (v y)) π)
    (intQ : Integrable (fun y => score ψ (v y)) π) :
    (∫ y, score e (v y) ∂π) ≤ 2*(∫ y, score ψ (v y) ∂π) + 2*‖e-ψ‖^2 := by
  have h : ∀ᵐ y ∂π, score e (v y) ≤ 2*score ψ (v y) + 2*‖e-ψ‖^2 := by
    filter_upwards [normBound] with y hy
    have diff := (norm_inner_le_norm (𝕜 := ℂ) (e-ψ) (v y)).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    rw [mul_one] at diff
    have triangle : ‖inner ℂ e (v y)‖ ≤ ‖inner ℂ ψ (v y)‖ + ‖e-ψ‖ := calc
      _ = ‖inner ℂ ψ (v y) + inner ℂ (e-ψ) (v y)‖ := by rw [← inner_add_left]; abel_nf
      _ ≤ _ := (norm_add_le ..).trans (add_le_add_right diff _)
    have hh := pow_le_pow_left₀ (norm_nonneg _) triangle 2
    unfold score
    nlinarith only [hh, sq_nonneg (‖inner ℂ ψ (v y)‖ - ‖e-ψ‖)]
  calc (∫ y, score e (v y) ∂π) ≤ ∫ y, 2*score ψ (v y) + 2*‖e-ψ‖^2 ∂π :=
        integral_mono_ae intE ((intQ.const_mul 2).add (integrable_const _)) h
       _ = _ := by rw [integral_add (intQ.const_mul 2) (integrable_const _), integral_const_mul]; simp

/-- The negative test works along any strongly recovering exhaustion,
including cut-dependent packets and cut states. -/
theorem checked_localizing_cut_fails {κ : Type*} {F : Filter κ} {π : Measure Y} [IsProbabilityMeasure π]
    {area : Y → ℝ} (meas : Measurable area) (regular : π.map area ≪ volume)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H} (unit : ‖ψ‖ = 1)
    {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ) (v : κ → Y → H)
    (normBound : ∀ k, ∀ᵐ y ∂π, ‖v k y‖ ≤ 1)
    (e : κ → H) (recovers : Tendsto e F (𝓝 ψ))
    (intE : ∀ k, Integrable (fun y => score (e k) (v k y)) π)
    (intQ : ∀ k, Integrable (fun y => score ψ (v k y)) π)
    (intR : ∀ k, Integrable (fun y => ‖S (v k y) - (area y : ℂ) • v k y‖^2) π)
    (localizes : Tendsto (fun k => ∫ y, ‖S (v k y) - (area y : ℂ) • v k y‖^2 ∂π) F (𝓝 0))
    (B : ℝ) {ε m : ℝ} (small : ε < m) :
    ∀ᶠ k in F, B*(∫ y, score (e k) (v k y) ∂π) + ε < m := by
  have hQ := localizing_packets_lose_seed meas S symm unit eigen
    (regular_area_ae_ne meas regular t) v normBound intQ intR localizes
  have hD : Tendsto (fun k => ‖e k-ψ‖^2) F (𝓝 0) := by
    simpa using ((recovers.sub (tendsto_const_nhds (x := ψ))).norm.pow 2)
  have upper : Tendsto (fun k => 2*(∫ y, score ψ (v k y) ∂π)+2*‖e k-ψ‖^2) F (𝓝 0) := by
    simpa using (hQ.const_mul 2).add (hD.const_mul 2)
  have hE := squeeze_zero
    (fun k => integral_nonneg (μ := π) (show ∀ y, 0 ≤ score (e k) (v k y) from fun y => sq_nonneg _))
    (fun k => moving_seed_bound (e k) ψ (v k) (normBound k) (intE k) (intQ k)) upper
  have lim : Tendsto (fun k => B*(∫ y, score (e k) (v k y) ∂π)+ε) F (𝓝 ε) := by
    simpa using (hE.const_mul B).add_const ε
  exact lim.eventually_lt_const small

end
end NullConeBoundary


theorem solution {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]  {κ : Type*} {F : Filter κ} {π : Measure Y} [IsProbabilityMeasure π]
    {area : Y → ℝ} (meas : Measurable area) (regular : π.map area ≪ volume)
    (S : H →ₗ[ℂ] H) (symm : S.IsSymmetric) {ψ : H} (unit : ‖ψ‖ = 1)
    {t : ℝ} (eigen : S ψ = (t : ℂ) • ψ) (v : κ → Y → H)
    (normBound : ∀ k, ∀ᵐ y ∂π, ‖v k y‖ ≤ 1)
    (e : κ → H) (recovers : Tendsto e F (𝓝 ψ))
    (intE : ∀ k, Integrable (fun y => ‖inner ℂ (e k) (v k y)‖^2) π)
    (intQ : ∀ k, Integrable (fun y => ‖inner ℂ ψ (v k y)‖^2) π)
    (intR : ∀ k, Integrable (fun y => ‖S (v k y) - (area y : ℂ) • v k y‖^2) π)
    (localizes : Tendsto (fun k => ∫ y, ‖S (v k y) - (area y : ℂ) • v k y‖^2 ∂π) F (𝓝 0))
    (B : ℝ) {ε m : ℝ} (small : ε < m) :
    ∀ᶠ k in F, B*(∫ y, ‖inner ℂ (e k) (v k y)‖^2 ∂π) + ε < m := by
  exact NullConeBoundary.checked_localizing_cut_fails meas regular S symm unit eigen v normBound e recovers intE intQ intR localizes B small
