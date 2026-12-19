-- Prove2me | solution 1 for RobustTrust.binary_tre_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:08:28.002416+00:00
-- url     : https://prove2.me/submissions/241f1617-d621-42fe-a61c-940f45955e44

import Mathlib
import Definitions.hex_f9.hex_01.Def_RobustTrust_Binary_v2
import Definitions.hex_c4.hex_02.Def_RobustTrust_Menus
import Theorems.hex_a0.hex_ef.Thm_RobustTrust_lemma_2
import Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc
import Theorems.hex_22.hex_f6.Thm_RobustTrust_binary_tangent_cutoff
open MeasureTheory ProbabilityTheory Set
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace RobustTrust
namespace BT

/-! ### Binary beliefs -/

lemma bb1 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (binBelief x).1 1 = x := by
  simp [binBelief, hx.1, hx.2]

lemma bb0 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : (binBelief x).1 0 = 1 - x := by
  simp [binBelief, hx.1, hx.2]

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

lemma cont_coord (i : Fin 2) : Continuous (fun a : Belief (Fin 2) => a.1 i) :=
  (continuous_apply i).comp continuous_subtype_val

lemma meas_y : Measurable (fun a : Belief (Fin 2) => a.1 1) := (cont_coord 1).measurable

lemma cont_bb : Continuous binBelief := by
  unfold binBelief
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma dot_bin (m : Belief (Fin 2)) (w : Fin 2 → ℝ) :
    dot m.1 w = w 0 + m.1 1 * (w 1 - w 0) := by
  unfold dot; rw [Fin.sum_univ_two, c0]; ring

/-! ### Clamping -/

noncomputable def cl (lo hi x : ℝ) : ℝ := max lo (min x hi)

lemma cl_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : cl lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

lemma cl_of_mem {lo hi x : ℝ} (hx : x ∈ Icc lo hi) : cl lo hi x = x := by
  unfold cl; rw [min_eq_left hx.2, max_eq_right hx.1]

lemma cl_of_le {lo hi x : ℝ} (h : lo ≤ hi) (hx : x ≤ lo) : cl lo hi x = lo := by
  unfold cl; rw [min_eq_left (hx.trans h), max_eq_left hx]

lemma cl_of_ge {lo hi x : ℝ} (h : lo ≤ hi) (hx : hi ≤ x) : cl lo hi x = hi := by
  unfold cl; rw [min_eq_right hx, max_eq_right h]

lemma cont_cl (lo hi : ℝ) : Continuous (cl lo hi) :=
  continuous_const.max (continuous_id.min continuous_const)

noncomputable def clB (lo hi : ℝ) (m : Belief (Fin 2)) : Belief (Fin 2) :=
  binBelief (cl lo hi (m.1 1))

lemma cont_clB (lo hi : ℝ) : Continuous (clB lo hi) :=
  cont_bb.comp ((cont_cl lo hi).comp (cont_coord 1))

/-! ### Interval-integral helpers -/

lemma ii_congr {f g : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (h : ∀ x ∈ uIoc a b, f x = g x) : IntervalIntegrable f volume a b :=
  hg.congr (fun x hx => (h x hx).symm)

lemma int_congr {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ uIoc a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x :=
  intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h)

/-! ### Integrals against `binTau` -/

section tau
variable {dens : ℝ → ℝ} (hd : ContinuousOn dens (Icc 0 1)) (hdp : ∀ x ∈ Icc (0:ℝ) 1, 0 < dens x)
  (hd1 : ∫ x in (0:ℝ)..1, dens x = 1)

include hd in
lemma ci {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : IntervalIntegrable (fun x => F x * dens x) volume u v :=
  ((hF.mul hd).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

include hd hdp in
lemma tau_integral (G : Belief (Fin 2) → ℝ) (hG : Measurable G) :
    ∫ s, G s ∂(binTau dens) = ∫ x in (0:ℝ)..1, G (binBelief x) * dens x := by
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (dens x)) (volume.restrict (Icc (0:ℝ) 1)) :=
    (hd.aestronglyMeasurable measurableSet_Icc).aemeasurable.ennreal_ofReal
  unfold binTau
  rw [integral_map cont_bb.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hdp x hx).le]; ring

include hd hdp hd1 in
lemma tau_prob : IsProbabilityMeasure (binTau dens) := by
  constructor
  unfold binTau
  rw [Measure.map_apply cont_bb.measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hd.integrableOn_compact isCompact_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (hdp x hx).le)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hd1,
    ENNReal.ofReal_one]


lemma mem0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma mem1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩

include hd hdp

lemma int_y (F : ℝ → ℝ) (hF : Measurable F) :
    ∫ s, F (s.1 1) ∂(binTau dens) = ∫ x in (0:ℝ)..1, F x * dens x := by
  rw [tau_integral hd hdp (fun s => F (s.1 1)) (hF.comp meas_y)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [bb1 hx]

lemma mean_eq : ∫ s, s.1 1 ∂(binTau dens) = binPrior dens := by
  rw [int_y hd hdp (fun x => x) measurable_id]; rfl

lemma Klo_eq {lo : ℝ} (hlo : lo ∈ Icc (0:ℝ) 1) :
    ∫ s, max (lo - s.1 1) 0 ∂(binTau dens) = ∫ x in (0:ℝ)..lo, (lo - x) * dens x := by
  rw [int_y hd hdp (fun x => max (lo - x) 0) (by fun_prop)]
  have hc : ContinuousOn (fun x : ℝ => max (lo - x) 0) (Icc 0 1) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci hd hc mem0 hlo) (ci hd hc hlo mem1)]
  have h1 : ∫ x in (0:ℝ)..lo, max (lo - x) 0 * dens x = ∫ x in (0:ℝ)..lo, (lo - x) * dens x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hlo.1] at hx
      rw [max_eq_left (by linarith [hx.2])]
  have h2 : ∫ x in lo..1, max (lo - x) 0 * dens x = ∫ x in lo..1, (0:ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hlo.2] at hx
      rw [max_eq_right (by linarith [hx.1]), zero_mul]
  rw [h1, h2, intervalIntegral.integral_zero, add_zero]

lemma Khi_eq {hi : ℝ} (hhi : hi ∈ Icc (0:ℝ) 1) :
    ∫ s, max (s.1 1 - hi) 0 ∂(binTau dens) = ∫ x in hi..1, (x - hi) * dens x := by
  rw [int_y hd hdp (fun x => max (x - hi) 0) (by fun_prop)]
  have hc : ContinuousOn (fun x : ℝ => max (x - hi) 0) (Icc 0 1) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci hd hc mem0 hhi) (ci hd hc hhi mem1)]
  have h1 : ∫ x in (0:ℝ)..hi, max (x - hi) 0 * dens x = ∫ x in (0:ℝ)..hi, (0:ℝ) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hhi.1] at hx
      rw [max_eq_right (by linarith [hx.2]), zero_mul]
  have h2 : ∫ x in hi..1, max (x - hi) 0 * dens x = ∫ x in hi..1, (x - hi) * dens x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le hhi.2] at hx
      rw [max_eq_left (by linarith [hx.1])]
  rw [h1, h2, intervalIntegral.integral_zero, zero_add]

lemma Jlo_eq {b lo : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    ∫ s, (if b < s.1 1 then s.1 1 - lo else 0) ∂(binTau dens) = ∫ x in b..1, (x - lo) * dens x := by
  have hF : Measurable (fun x : ℝ => if b < x then x - lo else 0) :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  rw [int_y hd hdp _ hF]
  have hc : ContinuousOn (fun x : ℝ => x - lo) (Icc 0 1) := by fun_prop
  have hz : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 1) := continuousOn_const
  have e1 : ∀ x ∈ uIoc 0 b, (fun x => (if b < x then x - lo else 0) * dens x) x = (fun x => 0 * dens x) x := by
    intro x hx; rw [uIoc_of_le hb.1] at hx; simp only [if_neg (not_lt.2 hx.2)]
  have e2 : ∀ x ∈ uIoc b 1, (fun x => (if b < x then x - lo else 0) * dens x) x = (fun x => (x - lo) * dens x) x := by
    intro x hx; rw [uIoc_of_le hb.2] at hx; simp only [if_pos hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_congr (ci hd hz mem0 hb) e1)
    (ii_congr (ci hd hc hb mem1) e2), int_congr e1, int_congr e2]
  simp

lemma Jhi_eq {b hi : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    ∫ s, (if b < s.1 1 then 0 else hi - s.1 1) ∂(binTau dens) = ∫ x in (0:ℝ)..b, (hi - x) * dens x := by
  have hF : Measurable (fun x : ℝ => if b < x then 0 else hi - x) :=
    Measurable.ite measurableSet_Ioi measurable_const (by fun_prop)
  rw [int_y hd hdp _ hF]
  have hc : ContinuousOn (fun x : ℝ => hi - x) (Icc 0 1) := by fun_prop
  have hz : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 1) := continuousOn_const
  have e1 : ∀ x ∈ uIoc 0 b, (fun x => (if b < x then 0 else hi - x) * dens x) x = (fun x => (hi - x) * dens x) x := by
    intro x hx; rw [uIoc_of_le hb.1] at hx; simp only [if_neg (not_lt.2 hx.2)]
  have e2 : ∀ x ∈ uIoc b 1, (fun x => (if b < x then 0 else hi - x) * dens x) x = (fun x => 0 * dens x) x := by
    intro x hx; rw [uIoc_of_le hb.2] at hx; simp only [if_pos hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii_congr (ci hd hc mem0 hb) e1)
    (ii_congr (ci hd hz hb mem1) e2), int_congr e1, int_congr e2]
  simp

end tau

/-! ### Pointwise identity behind the posterior -/

lemma ptwise1 {a e tb D1 D2 Klo Khi lo hi : ℝ} (y : ℝ) (hlh : lo ≤ hi) (hK1 : 0 < Klo) (hK2 : 0 < Khi)
    (h1 : a * Klo = e * (D1 - lo * tb)) (h2 : a * Khi = e * (hi * (1 - tb) - D2)) :
    cl lo hi y * (a + e * tb * (max (lo - y) 0 / Klo) + e * (1 - tb) * (max (y - hi) 0 / Khi)) =
      a * y + e * D1 * (max (lo - y) 0 / Klo) + e * D2 * (max (y - hi) 0 / Khi) := by
  rcases le_total y lo with hy | hy
  · rw [cl_of_le hlh hy, max_eq_left (by linarith), max_eq_right (by linarith)]
    simp only [zero_div, mul_zero, add_zero]
    field_simp
    linear_combination (lo - y) * h1
  · rcases le_total y hi with hy' | hy'
    · rw [cl_of_mem ⟨hy, hy'⟩, max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [cl_of_ge hlh hy', max_eq_right (by linarith), max_eq_left (by linarith)]
      simp only [zero_div, mul_zero, add_zero]
      field_simp
      linear_combination (hi - y) * h2

section post
variable (τ : Measure (Belief (Fin 2))) [IsProbabilityMeasure τ]

lemma bint {f : Belief (Fin 2) → ℝ} (hf : Measurable f) (K : ℝ) (hK : ∀ s, |f s| ≤ K)
    (μ : Measure (Belief (Fin 2))) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)

noncomputable def nuW (w : Belief (Fin 2) → ℝ) : Measure (Belief (Fin 2)) :=
  τ.withDensity (fun s => ENNReal.ofReal (w s))

lemma nuW_integral {w : Belief (Fin 2) → ℝ} (hw : Measurable w) (hw0 : ∀ s, 0 ≤ w s)
    (φ : Belief (Fin 2) → ℝ) : ∫ m, φ m ∂(nuW τ w) = ∫ s, w s * φ s ∂τ := by
  unfold nuW
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext s; rw [ENNReal.toReal_ofReal (hw0 s), smul_eq_mul]

lemma nuW_apply {w : Belief (Fin 2) → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hint : Integrable w τ)
    (A : Set (Belief (Fin 2))) (hA : MeasurableSet A) :
    (nuW τ w A).toReal = ∫ s in A, w s ∂τ := by
  unfold nuW
  rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (Filter.Eventually.of_forall fun s => hw0 s),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun s _ => hw0 s)]

lemma nuW_prob {w : Belief (Fin 2) → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hint : Integrable w τ)
    (h1 : ∫ s, w s ∂τ = 1) : IsProbabilityMeasure (nuW τ w) := ⟨by
  unfold nuW
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun s => hw0 s), h1,
    ENNReal.ofReal_one]⟩

lemma nuW_null {w : Belief (Fin 2) → ℝ} (A : Set (Belief (Fin 2))) (hA : MeasurableSet A)
    (h0 : ∀ s ∈ A, w s = 0) : nuW τ w A = 0 := by
  unfold nuW
  rw [withDensity_apply _ hA, setLIntegral_congr_fun hA (g := fun _ => 0) (fun s hs => by
    simp [h0 s hs])]
  simp

omit τ in
noncomputable def side (b : ℝ) (ν1 ν2 : Measure (Belief (Fin 2))) (s : Belief (Fin 2)) :
    Measure (Belief (Fin 2)) := if b < s.1 1 then ν1 else ν2

omit τ in
noncomputable def betaK (b lam : ℝ) (ν1 ν2 : Measure (Belief (Fin 2))) :
    Kernel (Belief (Fin 2)) (Belief (Fin 2)) where
  toFun s := ENNReal.ofReal lam • side b ν1 ν2 s + ENNReal.ofReal (1 - lam) • Measure.dirac s
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have e : (fun s : Belief (Fin 2) =>
        (ENNReal.ofReal lam • side b ν1 ν2 s + ENNReal.ofReal (1 - lam) • Measure.dirac s) A) =
        fun s => ENNReal.ofReal lam * (if b < s.1 1 then ν1 A else ν2 A) +
          ENNReal.ofReal (1 - lam) * A.indicator 1 s := by
      funext s
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      unfold side; split_ifs <;> rfl
    show Measurable (fun s : Belief (Fin 2) =>
        (ENNReal.ofReal lam • side b ν1 ν2 s + ENNReal.ofReal (1 - lam) • Measure.dirac s) A)
    rw [e]
    exact ((Measurable.ite (measurableSet_lt measurable_const meas_y) measurable_const
      measurable_const).const_mul _).add ((measurable_const.indicator hA).const_mul _)

omit τ in
lemma betaK_markov {b lam : ℝ} (hlam : lam ∈ Icc (0:ℝ) 1) (ν1 ν2 : Measure (Belief (Fin 2)))
    [IsProbabilityMeasure ν1] [IsProbabilityMeasure ν2] : IsMarkovKernel (betaK b lam ν1 ν2) :=
  ⟨fun s => ⟨by
    show (ENNReal.ofReal lam • side b ν1 ν2 s + ENNReal.ofReal (1 - lam) • Measure.dirac s) univ = 1
    have : side b ν1 ν2 s univ = 1 := by unfold side; split_ifs <;> simp
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, this, measure_univ, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hlam.1 (by linarith [hlam.2])]
    simp⟩⟩

lemma comp_integral (β : ReportStrat (Fin 2)) (φ : Belief (Fin 2) → ℝ) (hφ : Measurable φ) (K : ℝ)
    (hK : ∀ x, |φ x| ≤ K) : ∫ m, φ m ∂(τ.bind β.1) = ∫ s, ∫ m, φ m ∂(β.1 s) ∂τ := by
  haveI := β.2
  have h1 : τ.bind β.1 = (τ ⊗ₘ β.1).snd := (Measure.snd_compProd τ β.1).symm
  rw [h1, Measure.snd, integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable,
    Measure.integral_compProd]
  exact Integrable.of_bound (hφ.comp measurable_snd).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hK p.2)

lemma msg_integral {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat (Fin 2)) (φ : Belief (Fin 2) → ℝ)
    (hφ : Measurable φ) (K : ℝ) (hK : ∀ x, |φ x| ≤ K) :
    ∫ m, φ m ∂(msgLaw τ α β) = α * ∫ s, φ s ∂τ + (1 - α) * ∫ s, ∫ m, φ m ∂(β.1 s) ∂τ := by
  haveI := β.2
  haveI : IsFiniteMeasure (τ.bind β.1) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ β.1.aemeasurable]
    simp
  unfold msgLaw
  rw [integral_add_measure ((bint hφ K hK τ).smul_measure ENNReal.ofReal_ne_top)
    ((bint hφ K hK _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hα.1, ENNReal.toReal_ofReal (by linarith [hα.2]),
    smul_eq_mul, smul_eq_mul, comp_integral τ β φ hφ K hK]

omit τ in
lemma side_prob (b : ℝ) (ν1 ν2 : Measure (Belief (Fin 2))) [IsProbabilityMeasure ν1]
    [IsProbabilityMeasure ν2] (s : Belief (Fin 2)) : IsProbabilityMeasure (side b ν1 ν2 s) := by
  unfold side; split_ifs <;> infer_instance

omit τ in
lemma betaK_integral {b lam : ℝ} (ν1 ν2 : Measure (Belief (Fin 2))) [IsProbabilityMeasure ν1]
    [IsProbabilityMeasure ν2] (φ : Belief (Fin 2) → ℝ) (hφ : Measurable φ) (K : ℝ)
    (hK : ∀ x, |φ x| ≤ K) (hlam : lam ∈ Icc (0:ℝ) 1) (s : Belief (Fin 2)) :
    ∫ m, φ m ∂(betaK b lam ν1 ν2 s) = lam * ((if b < s.1 1 then (1:ℝ) else 0) * ∫ m, φ m ∂ν1 +
      (1 - (if b < s.1 1 then (1:ℝ) else 0)) * ∫ m, φ m ∂ν2) + (1 - lam) * φ s := by
  haveI := side_prob b ν1 ν2 s
  show ∫ m, φ m ∂(ENNReal.ofReal lam • side b ν1 ν2 s + ENNReal.ofReal (1 - lam) • Measure.dirac s) = _
  rw [integral_add_measure ((bint hφ K hK _).smul_measure ENNReal.ofReal_ne_top)
    ((bint hφ K hK _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hlam.1, ENNReal.toReal_ofReal (by linarith [hlam.2]),
    smul_eq_mul, smul_eq_mul, integral_dirac]
  unfold side; split_ifs <;> ring

omit τ in
lemma betaK_real {b lam : ℝ} (ν1 ν2 : Measure (Belief (Fin 2))) [IsProbabilityMeasure ν1]
    [IsProbabilityMeasure ν2] (hlam : lam ∈ Icc (0:ℝ) 1) (s : Belief (Fin 2))
    (A : Set (Belief (Fin 2))) (hA : MeasurableSet A) :
    (betaK b lam ν1 ν2 s A).toReal = lam * ((if b < s.1 1 then (1:ℝ) else 0) * (ν1 A).toReal +
      (1 - (if b < s.1 1 then (1:ℝ) else 0)) * (ν2 A).toReal) + (1 - lam) * A.indicator 1 s := by
  haveI := side_prob b ν1 ν2 s
  show ((ENNReal.ofReal lam • side b ν1 ν2 s + ENNReal.ofReal (1 - lam) • Measure.dirac s) A).toReal = _
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.1,
    ENNReal.toReal_ofReal (by linarith [hlam.2]), Measure.dirac_apply' _ hA]
  have : (A.indicator 1 s : ENNReal).toReal = A.indicator 1 s := by
    by_cases h : s ∈ A <;> simp [h]
  rw [this]
  unfold side; split_ifs <;> ring

lemma lin3 {f g h : Belief (Fin 2) → ℝ} (hf : Integrable f τ) (hg : Integrable g τ)
    (hh : Integrable h τ) (c0 c1 c2 : ℝ) :
    ∫ s, (c0 * f s + c1 * g s + c2 * h s) ∂τ = c0 * ∫ s, f s ∂τ + c1 * ∫ s, g s ∂τ + c2 * ∫ s, h s ∂τ := by
  have e1 : ∫ s, (c0 * f s + c1 * g s + c2 * h s) ∂τ =
      ∫ s, (c0 * f s + c1 * g s) ∂τ + ∫ s, c2 * h s ∂τ :=
    integral_add ((hf.const_mul c0).add (hg.const_mul c1)) (hh.const_mul c2)
  have e2 : ∫ s, (c0 * f s + c1 * g s) ∂τ = ∫ s, c0 * f s ∂τ + ∫ s, c1 * g s ∂τ :=
    integral_add (hf.const_mul c0) (hg.const_mul c1)
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]

omit τ in
lemma lin3' {μ : Measure (Belief (Fin 2))} {f g h : Belief (Fin 2) → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (c0 c1 c2 : ℝ) :
    ∫ s, (c0 * f s + c1 * g s + c2 * h s) ∂μ = c0 * ∫ s, f s ∂μ + c1 * ∫ s, g s ∂μ + c2 * ∫ s, h s ∂μ := by
  have e1 : ∫ s, (c0 * f s + c1 * g s + c2 * h s) ∂μ =
      ∫ s, (c0 * f s + c1 * g s) ∂μ + ∫ s, c2 * h s ∂μ :=
    integral_add ((hf.const_mul c0).add (hg.const_mul c1)) (hh.const_mul c2)
  have e2 : ∫ s, (c0 * f s + c1 * g s) ∂μ = ∫ s, c0 * f s ∂μ + ∫ s, c1 * g s ∂μ :=
    integral_add (hf.const_mul c0) (hg.const_mul c1)
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]

lemma integ_id (A : Set (Belief (Fin 2))) {F Y W1 W2 : Belief (Fin 2) → ℝ}
    (hF : Measurable F) (hY : Measurable Y) (hW1 : Measurable W1) (hW2 : Measurable W2)
    (KF KY K1 K2 : ℝ) (hFb : ∀ s, |F s| ≤ KF) (hYb : ∀ s, |Y s| ≤ KY) (h1b : ∀ s, |W1 s| ≤ K1)
    (h2b : ∀ s, |W2 s| ≤ K2) (c0 c1 c2 d1 d2 : ℝ)
    (h : ∀ s, F s * (c0 + c1 * W1 s + c2 * W2 s) = c0 * Y s + d1 * W1 s + d2 * W2 s) :
    c0 * ∫ s in A, F s ∂τ + c1 * ∫ s in A, F s * W1 s ∂τ + c2 * ∫ s in A, F s * W2 s ∂τ =
      c0 * ∫ s in A, Y s ∂τ + d1 * ∫ s in A, W1 s ∂τ + d2 * ∫ s in A, W2 s ∂τ := by
  have hb : ∀ {G : Belief (Fin 2) → ℝ}, Measurable G → ∀ K, (∀ s, |G s| ≤ K) →
      Integrable G (τ.restrict A) := fun hG K hK => bint hG K hK _
  have hFW1 : ∀ s, |F s * W1 s| ≤ KF * K1 := fun s => by
    rw [abs_mul]; exact mul_le_mul (hFb s) (h1b s) (abs_nonneg _) ((abs_nonneg _).trans (hFb s))
  have hFW2 : ∀ s, |F s * W2 s| ≤ KF * K2 := fun s => by
    rw [abs_mul]; exact mul_le_mul (hFb s) (h2b s) (abs_nonneg _) ((abs_nonneg _).trans (hFb s))
  rw [← lin3' (hb hF _ hFb) (hb (G := fun s => F s * W1 s) (hF.mul hW1) _ hFW1) (hb (G := fun s => F s * W2 s) (hF.mul hW2) _ hFW2),
    ← lin3' (hb hY _ hYb) (hb hW1 _ h1b) (hb hW2 _ h2b)]
  congr 1; funext s; rw [← h s]; ring

lemma post_main {α lam lo hi b Klo Khi : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (hlam : lam ∈ Icc (0:ℝ) 1)
    (hlh : lo ≤ hi) (hlo : lo ∈ Icc (0:ℝ) 1) (hhi : hi ∈ Icc (0:ℝ) 1)
    (hKlo : ∫ s, max (lo - s.1 1) 0 ∂τ = Klo) (hKhi : ∫ s, max (s.1 1 - hi) 0 ∂τ = Khi)
    (hK1 : 0 < Klo) (hK2 : 0 < Khi)
    (hbal1 : (α + (1 - α) * (1 - lam)) * Klo =
      (1 - α) * lam * ∫ s, (if b < s.1 1 then s.1 1 - lo else 0) ∂τ)
    (hbal2 : (α + (1 - α) * (1 - lam)) * Khi =
      (1 - α) * lam * ∫ s, (if b < s.1 1 then 0 else hi - s.1 1) ∂τ)
    (β : ReportStrat (Fin 2)) [IsProbabilityMeasure (nuW τ (fun s => max (lo - s.1 1) 0 / Klo))]
    [IsProbabilityMeasure (nuW τ (fun s => max (s.1 1 - hi) 0 / Khi))]
    (hβ : β.1 = betaK b lam (nuW τ (fun s => max (lo - s.1 1) 0 / Klo))
      (nuW τ (fun s => max (s.1 1 - hi) 0 / Khi))) :
    IsPosterior τ α β (clB lo hi) := by
  set w1 : Belief (Fin 2) → ℝ := fun s => max (lo - s.1 1) 0 / Klo with hw1
  set w2 : Belief (Fin 2) → ℝ := fun s => max (s.1 1 - hi) 0 / Khi with hw2
  set ν1 := nuW τ w1
  set ν2 := nuW τ w2
  have hy := fun s : Belief (Fin 2) => coord_mem s 1
  have hw1m : Measurable w1 := ((measurable_const.sub meas_y).max measurable_const).div_const _
  have hw2m : Measurable w2 := ((meas_y.sub measurable_const).max measurable_const).div_const _
  have hw10 : ∀ s, 0 ≤ w1 s := fun s => div_nonneg (le_max_right _ _) hK1.le
  have hw20 : ∀ s, 0 ≤ w2 s := fun s => div_nonneg (le_max_right _ _) hK2.le
  have hw1b : ∀ s, |w1 s| ≤ 1 / Klo := fun s => by
    rw [abs_of_nonneg (hw10 s)]
    exact div_le_div_of_nonneg_right (max_le (by linarith [(hy s).1, hlo.2]) zero_le_one) hK1.le
  have hw2b : ∀ s, |w2 s| ≤ 1 / Khi := fun s => by
    rw [abs_of_nonneg (hw20 s)]
    exact div_le_div_of_nonneg_right (max_le (by linarith [(hy s).2, hhi.1]) zero_le_one) hK2.le
  have hw1i : Integrable w1 τ := bint hw1m _ hw1b τ
  have hw2i : Integrable w2 τ := bint hw2m _ hw2b τ
  set χ : Belief (Fin 2) → ℝ := fun s => if b < s.1 1 then (1:ℝ) else 0 with hχ
  have hχm : Measurable χ :=
    Measurable.ite (measurableSet_lt measurable_const meas_y) measurable_const measurable_const
  have hχb : ∀ s, |χ s| ≤ 1 := fun s => by simp only [χ]; split_ifs <;> simp
  have hχi : Integrable χ τ := bint hχm 1 hχb τ
  have h1i : Integrable (fun _ : Belief (Fin 2) => (1:ℝ)) τ := integrable_const 1
  set tb := ∫ s, χ s ∂τ
  set a := α + (1 - α) * (1 - lam)
  set e := (1 - α) * lam
  -- the four constants for ω = 1
  have hyi : Integrable (fun s : Belief (Fin 2) => s.1 1) τ :=
    bint meas_y 1 (fun s => by rw [abs_le]; constructor <;> linarith [(hy s).1, (hy s).2]) τ
  have hyχi : Integrable (fun s : Belief (Fin 2) => s.1 1 * χ s) τ :=
    bint (f := fun s => s.1 1 * χ s) (meas_y.mul hχm) 1 (fun s => by
      show |s.1 1 * χ s| ≤ 1
      rw [abs_mul]; have := hχb s; have := hy s
      rw [abs_of_nonneg this.1]; nlinarith [abs_nonneg (χ s), mul_nonneg (sub_nonneg.2 this.2) (abs_nonneg (χ s))]) τ
  set D1 := ∫ s, s.1 1 * χ s ∂τ
  set D2 := ∫ s, s.1 1 * (1 - χ s) ∂τ
  have eD2 : D2 = ∫ s, s.1 1 ∂τ - D1 := by
    rw [← integral_sub hyi hyχi]; show ∫ s, s.1 1 * (1 - χ s) ∂τ = _; congr 1; funext s; ring
  have eJlo : ∫ s, (if b < s.1 1 then s.1 1 - lo else 0) ∂τ = D1 - lo * tb := by
    have : ∫ s, (if b < s.1 1 then s.1 1 - lo else 0) ∂τ =
        ∫ s, (1 * (s.1 1 * χ s) + (-lo) * χ s + 0 * (1:ℝ)) ∂τ :=
      integral_congr_ae (Filter.Eventually.of_forall fun s => by simp only [χ]; split_ifs <;> ring)
    rw [this, lin3 τ hyχi hχi h1i]; ring
  have hy1χi : Integrable (fun s : Belief (Fin 2) => s.1 1 * (1 - χ s)) τ :=
    bint (f := fun s => s.1 1 * (1 - χ s)) (meas_y.mul (measurable_const.sub hχm)) 1 (fun s => by
      show |s.1 1 * (1 - χ s)| ≤ 1
      have h1 := hy s
      have h2 : 0 ≤ 1 - χ s ∧ 1 - χ s ≤ 1 := by simp only [χ]; split_ifs <;> norm_num
      rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]; nlinarith [mul_nonneg (sub_nonneg.2 h1.2) h2.1]) τ
  have eJhi : ∫ s, (if b < s.1 1 then 0 else hi - s.1 1) ∂τ = hi * (1 - tb) - D2 := by
    have : ∫ s, (if b < s.1 1 then 0 else hi - s.1 1) ∂τ =
        ∫ s, ((-1) * (s.1 1 * (1 - χ s)) + (-hi) * χ s + hi * (1:ℝ)) ∂τ :=
      integral_congr_ae (Filter.Eventually.of_forall fun s => by simp only [χ]; split_ifs <;> ring)
    rw [this, lin3 τ hy1χi hχi h1i]; simp only [integral_const, smul_eq_mul]
    simp [D2, tb]; ring
  have hb1 : a * Klo = e * (D1 - lo * tb) := by rw [← eJlo]; linarith
  have hb2 : a * Khi = e * (hi * (1 - tb) - D2) := by rw [← eJhi]; linarith
  -- probability of ν's
  refine ⟨(cont_clB lo hi).measurable, fun ω A hA => ?_⟩
  set f : Belief (Fin 2) → ℝ := fun m => (clB lo hi m).1 ω
  have hfm : Measurable f := ((cont_coord ω).comp (cont_clB lo hi)).measurable
  set φ := A.indicator f
  have hφm : Measurable φ := hfm.indicator hA
  have hφb : ∀ x, |φ x| ≤ 1 := fun x => by
    simp only [φ]; by_cases h : x ∈ A
    · rw [indicator_of_mem h, abs_le]; constructor <;> linarith [(coord_mem (clB lo hi x) ω).1,
        (coord_mem (clB lo hi x) ω).2]
    · rw [indicator_of_notMem h]; simp
  have hφi : Integrable φ τ := bint hφm 1 hφb τ
  rw [← integral_indicator hA, msg_integral τ hα β φ hφm 1 hφb, hβ]
  have hin : ∀ s, ∫ m, φ m ∂(betaK b lam ν1 ν2 s) =
      lam * (χ s * ∫ m, φ m ∂ν1 + (1 - χ s) * ∫ m, φ m ∂ν2) + (1 - lam) * φ s :=
    fun s => betaK_integral ν1 ν2 φ hφm 1 hφb hlam s
  have hre : ∀ s, (betaK b lam ν1 ν2 s A).toReal =
      lam * (χ s * (ν1 A).toReal + (1 - χ s) * (ν2 A).toReal) + (1 - lam) * A.indicator 1 s :=
    fun s => betaK_real ν1 ν2 hlam s A hA
  rw [integral_congr_ae (Filter.Eventually.of_forall hin),
    integral_congr_ae (Filter.Eventually.of_forall fun s => congrArg (fun t => s.1 ω * t) (hre s))]
  set I1 := ∫ m, φ m ∂ν1
  set I2 := ∫ m, φ m ∂ν2
  set R1 := (ν1 A).toReal
  set R2 := (ν2 A).toReal
  have hyω : Measurable (fun s : Belief (Fin 2) => s.1 ω) := (cont_coord ω).measurable
  have hyωb : ∀ s : Belief (Fin 2), |s.1 ω| ≤ 1 := fun s => by
    rw [abs_le]; constructor <;> linarith [(coord_mem s ω).1, (coord_mem s ω).2]
  have hyωi : Integrable (fun s : Belief (Fin 2) => s.1 ω) τ := bint hyω 1 hyωb τ
  have hyωχ : Integrable (fun s : Belief (Fin 2) => s.1 ω * χ s) τ :=
    bint (f := fun s => s.1 ω * χ s) (hyω.mul hχm) 1 (fun s => by
      show |s.1 ω * χ s| ≤ 1
      rw [abs_mul]; nlinarith [abs_nonneg (χ s), abs_nonneg (s.1 ω), hχb s, hyωb s,
        mul_nonneg (sub_nonneg.2 (hyωb s)) (abs_nonneg (χ s))]) τ
  have hyωχ' : Integrable (fun s : Belief (Fin 2) => s.1 ω * (1 - χ s)) τ := by
    have := hyωi.sub hyωχ
    refine this.congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]; ring
  have hyωA : Integrable (fun s : Belief (Fin 2) => s.1 ω * A.indicator 1 s) τ :=
    bint (f := fun s => s.1 ω * A.indicator 1 s) (hyω.mul (measurable_const.indicator hA)) 1
      (fun s => by
        show |s.1 ω * A.indicator 1 s| ≤ 1
        by_cases h : s ∈ A <;> simp [h, hyωb s]) τ
  set Dω1 := ∫ s, s.1 ω * χ s ∂τ
  set Dω2 := ∫ s, s.1 ω * (1 - χ s) ∂τ
  have eL : ∫ s, (lam * (χ s * I1 + (1 - χ s) * I2) + (1 - lam) * φ s) ∂τ =
      lam * I1 * tb + lam * I2 * 1 + (1 - lam) * ∫ s, φ s ∂τ - lam * I2 * tb := by
    have : ∫ s, (lam * (χ s * I1 + (1 - χ s) * I2) + (1 - lam) * φ s) ∂τ =
        ∫ s, ((lam * I1 - lam * I2) * χ s + (lam * I2) * (1:ℝ) + (1 - lam) * φ s) ∂τ :=
      integral_congr_ae (Filter.Eventually.of_forall fun s => by ring)
    rw [this, lin3 τ hχi h1i hφi]; simp; ring
  have eR : ∫ s, s.1 ω * (lam * (χ s * R1 + (1 - χ s) * R2) + (1 - lam) * A.indicator 1 s) ∂τ =
      lam * R1 * Dω1 + lam * R2 * Dω2 + (1 - lam) * ∫ s in A, s.1 ω ∂τ := by
    have : ∫ s, s.1 ω * (lam * (χ s * R1 + (1 - χ s) * R2) + (1 - lam) * A.indicator 1 s) ∂τ =
        ∫ s, ((lam * R1) * (s.1 ω * χ s) + (lam * R2) * (s.1 ω * (1 - χ s)) +
          (1 - lam) * (s.1 ω * A.indicator 1 s)) ∂τ :=
      integral_congr_ae (Filter.Eventually.of_forall fun s => by ring)
    rw [this, lin3 τ hyωχ hyωχ' hyωA]
    have : ∫ s, s.1 ω * A.indicator 1 s ∂τ = ∫ s in A, s.1 ω ∂τ := by
      rw [← integral_indicator hA]; congr 1; funext s
      by_cases h : s ∈ A <;> simp [h]
    rw [this]
  rw [eL, eR]
  -- convert to set integrals
  have eφ : ∫ s, φ s ∂τ = ∫ s in A, f s ∂τ := integral_indicator hA
  have eI1 : I1 = ∫ s in A, f s * w1 s ∂τ := by
    rw [show I1 = ∫ s, w1 s * φ s ∂τ from nuW_integral τ hw1m hw10 φ, ← integral_indicator hA]; congr 1; funext s
    by_cases h : s ∈ A <;> simp [h, φ, mul_comm]
  have eI2 : I2 = ∫ s in A, f s * w2 s ∂τ := by
    rw [show I2 = ∫ s, w2 s * φ s ∂τ from nuW_integral τ hw2m hw20 φ, ← integral_indicator hA]; congr 1; funext s
    by_cases h : s ∈ A <;> simp [h, φ, mul_comm]
  have eR1 : R1 = ∫ s in A, w1 s ∂τ := nuW_apply τ hw10 hw1i A hA
  have eR2 : R2 = ∫ s in A, w2 s ∂τ := nuW_apply τ hw20 hw2i A hA
  -- pointwise identity
  have hcl : ∀ s : Belief (Fin 2), f s = (if ω = 1 then 1 else -1) * cl lo hi (s.1 1) +
      (if ω = 1 then 0 else 1) := fun s => by
    have hm : cl lo hi (s.1 1) ∈ Icc (0:ℝ) 1 :=
      ⟨hlo.1.trans (cl_mem hlh _).1, (cl_mem hlh _).2.trans hhi.2⟩
    simp only [f, clB]
    obtain rfl | rfl : ω = 0 ∨ ω = 1 := by fin_cases ω <;> simp
    · simp [bb0 hm]; ring
    · simp [bb1 hm]
  have hD01 : Dω1 = (if ω = 1 then 1 else -1) * D1 + (if ω = 1 then 0 else 1) * tb := by
    obtain rfl | rfl : ω = 0 ∨ ω = 1 := by fin_cases ω <;> simp
    · simp only [Dω1, D1, tb]
      rw [integral_congr_ae (g := fun s => (-1) * (s.1 1 * χ s) + 1 * χ s + 0 * (1:ℝ))
        (Filter.Eventually.of_forall fun s => by simp only [c0]; ring), lin3 τ hyχi hχi h1i]
      simp
    · simp [Dω1, D1]
  have hD02 : Dω2 = (if ω = 1 then 1 else -1) * D2 + (if ω = 1 then 0 else 1) * (1 - tb) := by
    obtain rfl | rfl : ω = 0 ∨ ω = 1 := by fin_cases ω <;> simp
    · simp only [Dω2, D2, tb]
      rw [integral_congr_ae (g := fun s => (-1) * (s.1 1 * (1 - χ s)) + (-1) * χ s + 1 * (1:ℝ))
        (Filter.Eventually.of_forall fun s => by simp only [c0]; ring), lin3 τ hy1χi hχi h1i]
      simp; ring
    · simp [Dω2, D2]
  have hptw : ∀ s, f s * (a + e * tb * w1 s + e * (1 - tb) * w2 s) =
      a * s.1 ω + e * Dω1 * w1 s + e * Dω2 * w2 s := fun s => by
    have P := ptwise1 (s.1 1) hlh hK1 hK2 hb1 hb2
    simp only [w1, w2] at P ⊢
    rw [hcl s, hD01, hD02]
    obtain rfl | rfl : ω = 0 ∨ ω = 1 := by fin_cases ω <;> simp
    · simp only [c0]
      simp
      linear_combination (-1) * P
    · simp; linear_combination P
  have hfb : ∀ s, |f s| ≤ 1 := fun s => by
    rw [abs_le]; constructor <;> linarith [(coord_mem (clB lo hi s) ω).1, (coord_mem (clB lo hi s) ω).2]
  have key := integ_id τ A hfm hyω hw1m hw2m 1 1 _ _ hfb hyωb hw1b hw2b a (e * tb) (e * (1 - tb))
    (e * Dω1) (e * Dω2) hptw
  rw [eφ, eI1, eI2, eR1, eR2]
  simp only [a, e] at key
  linear_combination key

end post

section sel
variable (D : DecisionProblem (Fin 2))

lemma bo_iff (μ : Belief (Fin 2)) (σ : PrivStrat D) :
    IsBayesOptimal D μ σ ↔ ∀ v ∈ feasibleProfiles D, dot μ.1 v ≤ dot μ.1 (payoffProfile D σ) := by
  constructor
  · rintro h _ ⟨σ', rfl⟩; exact h σ'
  · intro h σ'; exact h _ ⟨σ', rfl⟩

lemma selW (hD : D.IsAdmissible) : ∃ gW : Belief (Fin 2) → (Fin 2 → ℝ), Measurable gW ∧
    ∀ μ, gW μ ∈ feasibleProfiles D ∧ ∀ v ∈ feasibleProfiles D, dot μ.1 v ≤ dot μ.1 (gW μ) := by
  have hW := lemma_2 D hD
  haveI : CompactSpace (feasibleProfiles D) := isCompact_iff_compactSpace.1 hW.1
  haveI : Nonempty (feasibleProfiles D) := by
    obtain ⟨a⟩ := hD.1
    exact ⟨⟨_, ⟨⟨Kernel.const D.Θ (Measure.dirac a), inferInstance⟩, rfl⟩⟩⟩
  have hdc : Continuous fun p : Belief (Fin 2) × feasibleProfiles D => dot p.1.1 p.2.1 := by
    unfold dot
    exact continuous_finset_sum _ fun ω _ =>
      ((continuous_apply ω).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply ω).comp (continuous_subtype_val.comp continuous_snd))
  set φ : Belief (Fin 2) × feasibleProfiles D → EReal := fun p => ((dot p.1.1 p.2.1 : ℝ) : EReal)
  have hφ : Continuous φ := continuous_coe_real_ereal.comp hdc
  obtain ⟨f, hf, hfmax⟩ := MeasurableSelection.exists_measurable_argmax_usc φ hφ.upperSemicontinuous
  refine ⟨fun m => (f m).1, measurable_subtype_coe.comp hf, fun m => ⟨(f m).2, fun w hw => ?_⟩⟩
  have h1 : φ (m, ⟨w, hw⟩) ≤ φ (m, f m) := by
    rw [hfmax m]; exact le_iSup (fun y => φ (m, y)) ⟨w, hw⟩
  simpa [φ] using h1

lemma trs {gW : Belief (Fin 2) → (Fin 2 → ℝ)}
    (hsel : ∀ μ, gW μ ∈ feasibleProfiles D ∧ ∀ v ∈ feasibleProfiles D, dot μ.1 v ≤ dot μ.1 (gW μ))
    {lo hi : ℝ} (hlh : lo ≤ hi) (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (σs : AgentStrat D)
    (hσ : ∀ m, stratProfile D σs m = gW (clB lo hi m)) :
    (∀ m, IsBayesOptimal D (clB lo hi m) (privAt D σs m)) ∧
      IsTRS D σs (trustInterval lo hi) (clB lo hi) := by
  have hbo : ∀ m, IsBayesOptimal D (clB lo hi m) (privAt D σs m) := fun m =>
    (bo_iff D _ _).2 fun v hv => by
      show dot _ v ≤ dot _ (stratProfile D σs m); rw [hσ m]; exact (hsel _).2 v hv
  have hcm : ∀ m : Belief (Fin 2), (clB lo hi m).1 1 = cl lo hi (m.1 1) := fun m =>
    bb1 ⟨hlo.trans (cl_mem hlh _).1, (cl_mem hlh _).2.trans hhi⟩
  refine ⟨hbo, ⟨binBelief lo, ?_⟩, ?_, fun m => ?_, fun m hm => ?_, fun m hm => ⟨⟨?_, ?_⟩, hbo m⟩⟩
  · show (binBelief lo).1 1 ∈ Icc lo hi
    rw [bb1 ⟨hlo, hlh.trans hhi⟩]; exact ⟨le_rfl, hlh⟩
  · exact (isClosed_Icc.preimage (cont_coord 1)).isCompact
  · show (clB lo hi m).1 1 ∈ Icc lo hi
    rw [hcm]; exact cl_mem hlh _
  · have e : clB lo hi m = m := by unfold clB; rw [cl_of_mem hm, bb_coord]
    have h := hbo m; rw [e] at h; exact h
  · show (clB lo hi m).1 1 ∈ Icc lo hi
    rw [hcm]; exact cl_mem hlh _
  · intro t ht0 ht1 q hq heq
    have h1 := congrFun heq 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [hcm] at h1
    have hq' : q.1 1 ∈ Icc lo hi := hq
    have hm' : ¬ (m.1 1 ∈ Icc lo hi) := hm
    rw [mem_Icc, not_and_or, not_le, not_le] at hm'
    rcases hm' with h | h
    · rw [cl_of_le hlh h.le] at h1; nlinarith [hq'.1]
    · rw [cl_of_ge hlh h.le] at h1; nlinarith [hq'.2]

end sel

section adv
variable (D : DecisionProblem (Fin 2))

lemma dot_abs_le (s : Belief (Fin 2)) (w : Fin 2 → ℝ) : |dot s.1 w| ≤ ‖w‖ := by
  unfold dot
  calc |∑ ω, s.1 ω * w ω| ≤ ∑ ω, |s.1 ω * w ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, s.1 ω * ‖w‖ := Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (s.2.1 ω)]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm w ω) (s.2.1 ω)
    _ = ‖w‖ := by rw [← Finset.sum_mul, s.2.2, one_mul]

lemma W_bound (hD : D.IsAdmissible) : ∃ B, ∀ w ∈ feasibleProfiles D, ‖w‖ ≤ B := by
  obtain ⟨B, hB⟩ := (lemma_2 D hD).1.isBounded.subset_closedBall 0
  exact ⟨B, fun w hw => by simpa using hB hw⟩

omit D in
lemma inner_meas (β : ReportStrat (Fin 2)) (F : Belief (Fin 2) × Belief (Fin 2) → ℝ)
    (hF : Measurable F) : Measurable (fun s => ∫ m, F (s, m) ∂(β.1 s)) := by
  haveI := β.2
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := β.1) hF.stronglyMeasurable).measurable

omit D in
lemma meas_dotg {g : Belief (Fin 2) → Fin 2 → ℝ} (hg : Measurable g) :
    Measurable (fun p : Belief (Fin 2) × Belief (Fin 2) => dot p.1.1 (g p.2)) := by
  unfold dot
  exact Finset.measurable_sum _ fun ω _ => (((cont_coord ω).measurable).comp measurable_fst).mul
    (((measurable_pi_apply ω).comp hg).comp measurable_snd)

lemma adv_of_pt {τ : Measure (Belief (Fin 2))} [IsProbabilityMeasure τ] {α : ℝ}
    (hα : α ∈ Icc (0:ℝ) 1) (σs : AgentStrat D) (βs : ReportStrat (Fin 2))
    (g : Belief (Fin 2) → Fin 2 → ℝ) (hg : Measurable g) (B : ℝ) (hgB : ∀ m, ‖g m‖ ≤ B)
    (hσ : ∀ m, stratProfile D σs m = g m)
    (hpt : ∀ s m', ∫ m, dot s.1 (g m) ∂(βs.1 s) ≤ dot s.1 (g m')) :
    IsAdversarial D τ α σs βs := by
  intro β'
  have e : stratProfile D σs = g := funext hσ
  unfold payoffV; rw [e]
  have hF := meas_dotg hg
  have hFb : ∀ (s m : Belief (Fin 2)), |dot s.1 (g m)| ≤ B := fun s m => (dot_abs_le s _).trans (hgB m)
  have hint : ∀ β : ReportStrat (Fin 2),
      Integrable (fun s => ∫ m, dot s.1 (g m) ∂(β.1 s)) τ := fun β => by
    haveI := β.2
    refine bint (inner_meas β _ hF) B (fun s => ?_) τ
    rw [← Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := β.1 s) (C := B)
      (f := fun m => dot s.1 (g m)) (Filter.Eventually.of_forall fun m => by
        rw [Real.norm_eq_abs]; exact hFb s m)
    simpa using this
  have hmono : ∫ s, ∫ m, dot s.1 (g m) ∂(βs.1 s) ∂τ ≤ ∫ s, ∫ m, dot s.1 (g m) ∂(β'.1 s) ∂τ := by
    refine integral_mono (hint βs) (hint β') fun s => ?_
    haveI := β'.2
    have hc : ∫ _m, (∫ m, dot s.1 (g m) ∂(βs.1 s)) ∂(β'.1 s) = ∫ m, dot s.1 (g m) ∂(βs.1 s) := by
      simp
    rw [← hc]
    exact integral_mono (integrable_const _)
      (bint (f := fun m => dot s.1 (g m)) (hF.comp (measurable_const.prodMk measurable_id)) B
        (hFb s) _) fun m => hpt s m
  have := mul_le_mul_of_nonneg_left hmono (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  linarith

omit D in
lemma dbt {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (w : Fin 2 → ℝ) :
    dot (binBelief t).1 w = w 0 + t * (w 1 - w 0) := by
  rw [dot_bin, bb1 ht]

omit D in
lemma qc_lo {p1 q1 p2 q2 c x t : ℝ} (hc : c < x) (h1 : p2 + c * q2 ≤ p1 + c * q1)
    (h2 : p1 + x * q1 ≤ p2 + x * q2) (ht : x ≤ t) : p1 + t * q1 ≤ p2 + t * q2 := by
  have : q1 ≤ q2 := by nlinarith
  nlinarith

omit D in
lemma qc_hi {p1 q1 p2 q2 c x t : ℝ} (hc : x < c) (h1 : p2 + c * q2 ≤ p1 + c * q1)
    (h2 : p1 + x * q1 ≤ p2 + x * q2) (ht : t ≤ x) : p1 + t * q1 ≤ p2 + t * q2 := by
  have : q2 ≤ q1 := by nlinarith
  nlinarith

omit D in
lemma qc_profile {gW : Belief (Fin 2) → (Fin 2 → ℝ)} {W : Set (Fin 2 → ℝ)}
    (hsel : ∀ μ, gW μ ∈ W ∧ ∀ v ∈ W, dot μ.1 v ≤ dot μ.1 (gW μ))
    {lo hi x t : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hx : x ∈ Icc lo hi) (ht : t ∈ Icc (0:ℝ) 1) :
    (x ≤ t → dot (binBelief t).1 (gW (binBelief lo)) ≤ dot (binBelief t).1 (gW (binBelief x))) ∧
      (t ≤ x → dot (binBelief t).1 (gW (binBelief hi)) ≤ dot (binBelief t).1 (gW (binBelief x))) := by
  have hm : ∀ z, z ∈ Icc lo hi → z ∈ Icc (0:ℝ) 1 := fun z hz => ⟨hlo.trans hz.1, hz.2.trans hhi⟩
  have hlo' := hm lo ⟨le_rfl, hx.1.trans hx.2⟩
  have hhi' := hm hi ⟨hx.1.trans hx.2, le_rfl⟩
  have hx' := hm x hx
  have bo : ∀ z z', z ∈ Icc (0:ℝ) 1 →
      dot (binBelief z).1 (gW (binBelief z')) ≤ dot (binBelief z).1 (gW (binBelief z)) :=
    fun z z' _ => (hsel _).2 _ (hsel _).1
  rw [dbt ht, dbt ht, dbt ht]
  constructor
  · intro hxt
    rcases hx.1.eq_or_lt with e | e
    · rw [e]
    · have h1 := bo lo x hlo'; have h2 := bo x lo hx'
      rw [dbt hlo', dbt hlo'] at h1; rw [dbt hx', dbt hx'] at h2
      exact qc_lo e h1 h2 hxt
  · intro htx
    rcases hx.2.eq_or_lt with e | e
    · rw [e]
    · have h1 := bo hi x hhi'; have h2 := bo x hi hx'
      rw [dbt hhi', dbt hhi'] at h1; rw [dbt hx', dbt hx'] at h2
      exact qc_hi e h1 h2 htx

lemma betaK_val {τ : Measure (Belief (Fin 2))} [IsProbabilityMeasure τ]
    {gW : Belief (Fin 2) → (Fin 2 → ℝ)} {lo hi b lam Klo Khi : ℝ} (hlh : lo ≤ hi)
    (hlam : lam ∈ Icc (0:ℝ) 1)
    [IsProbabilityMeasure (nuW τ (fun s => max (lo - s.1 1) 0 / Klo))]
    [IsProbabilityMeasure (nuW τ (fun s => max (s.1 1 - hi) 0 / Khi))]
    (g : Belief (Fin 2) → Fin 2 → ℝ) (hg : Measurable g) (B : ℝ) (hgB : ∀ m, ‖g m‖ ≤ B)
    (hcl : ∀ m, g m = gW (clB lo hi m)) (s : Belief (Fin 2)) :
    ∫ m, dot s.1 (g m) ∂(betaK b lam (nuW τ (fun s => max (lo - s.1 1) 0 / Klo))
        (nuW τ (fun s => max (s.1 1 - hi) 0 / Khi)) s) =
      lam * ((if b < s.1 1 then (1:ℝ) else 0) * dot s.1 (gW (binBelief lo)) +
        (1 - (if b < s.1 1 then (1:ℝ) else 0)) * dot s.1 (gW (binBelief hi))) +
      (1 - lam) * dot s.1 (g s) := by
  have hφ : Measurable (fun m => dot s.1 (g m)) :=
    (meas_dotg hg).comp (measurable_const.prodMk measurable_id)
  rw [betaK_integral _ _ (fun m => dot s.1 (g m)) hφ B
    (fun m => (dot_abs_le s _).trans (hgB m)) hlam]
  have h1 : ∫ m, dot s.1 (g m) ∂(nuW τ (fun s => max (lo - s.1 1) 0 / Klo)) =
      dot s.1 (gW (binBelief lo)) := by
    have hN : nuW τ (fun s => max (lo - s.1 1) 0 / Klo) {m | lo < m.1 1} = 0 :=
      nuW_null τ _ (measurableSet_lt measurable_const meas_y) fun m hm => by
        have : lo - m.1 1 ≤ 0 := by have : lo < m.1 1 := hm; linarith
        simp [max_eq_right this]
    rw [integral_congr_ae (g := fun _ => dot s.1 (gW (binBelief lo)))
      ((measure_eq_zero_iff_ae_notMem.1 hN).mono fun m hm => ?_)]
    · simp
    · have : m.1 1 ≤ lo := not_lt.1 hm
      show dot s.1 (g m) = _
      rw [hcl m]; unfold clB; rw [cl_of_le hlh this]
  have h2 : ∫ m, dot s.1 (g m) ∂(nuW τ (fun s => max (s.1 1 - hi) 0 / Khi)) =
      dot s.1 (gW (binBelief hi)) := by
    have hN : nuW τ (fun s => max (s.1 1 - hi) 0 / Khi) {m | m.1 1 < hi} = 0 :=
      nuW_null τ _ (measurableSet_lt meas_y measurable_const) fun m hm => by
        have : m.1 1 - hi ≤ 0 := by have : m.1 1 < hi := hm; linarith
        simp [max_eq_right this]
    rw [integral_congr_ae (g := fun _ => dot s.1 (gW (binBelief hi)))
      ((measure_eq_zero_iff_ae_notMem.1 hN).mono fun m hm => ?_)]
    · simp
    · have : hi ≤ m.1 1 := not_lt.1 hm
      show dot s.1 (g m) = _
      rw [hcl m]; unfold clB; rw [cl_of_ge hlh this]
  rw [h1, h2]

lemma betaK_M {τ : Measure (Belief (Fin 2))} {b lam : ℝ} {ν1 ν2 : Measure (Belief (Fin 2))}
    (h1 : ν1 (adviserSupport τ)ᶜ = 0) (h2 : ν2 (adviserSupport τ)ᶜ = 0) :
    ∀ s ∈ adviserSupport τ, betaK b lam ν1 ν2 s (adviserSupport τ)ᶜ = 0 := by
  intro s hs
  have hM : MeasurableSet (adviserSupport τ)ᶜ :=
    (Measure.isClosed_support (μ := τ)).measurableSet.compl
  show (ENNReal.ofReal lam • side b ν1 ν2 s + ENNReal.ofReal (1 - lam) • Measure.dirac s)
    (adviserSupport τ)ᶜ = 0
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hM,
    indicator_of_notMem (show s ∉ (adviserSupport τ)ᶜ from fun h => h hs)]
  have : side b ν1 ν2 s (adviserSupport τ)ᶜ = 0 := by unfold side; split_ifs <;> assumption
  simp [this]

omit D in
lemma nuW_M {τ : Measure (Belief (Fin 2))} (w : Belief (Fin 2) → ℝ) :
    nuW τ w (adviserSupport τ)ᶜ = 0 := by
  unfold nuW adviserSupport
  exact withDensity_absolutelyContinuous τ _ Measure.measure_compl_support

lemma main_gen (hD : D.IsAdmissible) {τ : Measure (Belief (Fin 2))} [IsProbabilityMeasure τ]
    {α : ℝ} (hα : α ∈ Icc (0:ℝ) 1) {lo hi b lam Klo Khi : ℝ} (hlh : lo ≤ hi)
    (hlo : lo ∈ Icc (0:ℝ) 1) (hhi : hi ∈ Icc (0:ℝ) 1) (hlam : lam ∈ Icc (0:ℝ) 1)
    (hKlo : ∫ s, max (lo - s.1 1) 0 ∂τ = Klo) (hKhi : ∫ s, max (s.1 1 - hi) 0 ∂τ = Khi)
    (hK1 : 0 < Klo) (hK2 : 0 < Khi)
    (hbal1 : (α + (1 - α) * (1 - lam)) * Klo =
      (1 - α) * lam * ∫ s, (if b < s.1 1 then s.1 1 - lo else 0) ∂τ)
    (hbal2 : (α + (1 - α) * (1 - lam)) * Khi =
      (1 - α) * lam * ∫ s, (if b < s.1 1 then 0 else hi - s.1 1) ∂τ)
    (htan : (lam = 1 ∧ ∀ (σl σh : PrivStrat D), IsBayesOptimal D (binBelief lo) σl →
      IsBayesOptimal D (binBelief hi) σh → ∀ t ∈ Icc (0:ℝ) 1,
        (t ≤ b → privPayoff D σh (binBelief t) ≤ privPayoff D σl (binBelief t)) ∧
        (b ≤ t → privPayoff D σl (binBelief t) ≤ privPayoff D σh (binBelief t))) ∨ lo = hi) :
    ∃ (σs : AgentStrat D) (βs : ReportStrat (Fin 2)) (p : Belief (Fin 2) → Belief (Fin 2))
      (P : Belief (Fin 2) → Belief (Fin 2)),
      (∀ s ∈ adviserSupport τ, βs.1 s (adviserSupport τ)ᶜ = 0) ∧ IsAdversarial D τ α σs βs ∧
      IsPosterior τ α βs p ∧ (∀ m, IsBayesOptimal D (p m) (privAt D σs m)) ∧
      IsTRS D σs (trustInterval lo hi) P := by
  obtain ⟨gW, hgWm, hsel⟩ := selW D hD
  obtain ⟨B, hB⟩ := W_bound D hD
  set g : Belief (Fin 2) → Fin 2 → ℝ := fun m => gW (clB lo hi m) with hgdef
  have hgm : Measurable g := hgWm.comp (cont_clB lo hi).measurable
  have hgB : ∀ m, ‖g m‖ ≤ B := fun m => hB _ (hsel _).1
  obtain ⟨σs, hσs⟩ := (lemma_2 D hD).2.2.2 g ⟨hgm, fun m => (hsel _).1⟩
  obtain ⟨hbo, htrs⟩ := trs D hsel hlh hlo.1 hhi.2 σs hσs
  set w1 : Belief (Fin 2) → ℝ := fun s => max (lo - s.1 1) 0 / Klo with hw1
  set w2 : Belief (Fin 2) → ℝ := fun s => max (s.1 1 - hi) 0 / Khi with hw2
  have hy := fun s : Belief (Fin 2) => coord_mem s 1
  have hw10 : ∀ s, 0 ≤ w1 s := fun s => div_nonneg (le_max_right _ _) hK1.le
  have hw20 : ∀ s, 0 ≤ w2 s := fun s => div_nonneg (le_max_right _ _) hK2.le
  have hw1i : Integrable w1 τ := bint (f := w1) (((measurable_const.sub meas_y).max measurable_const).div_const _)
    (1 / Klo) (fun s => by
      rw [abs_of_nonneg (hw10 s)]
      exact div_le_div_of_nonneg_right (max_le (by linarith [(hy s).1, hlo.2]) zero_le_one) hK1.le) τ
  have hw2i : Integrable w2 τ := bint (f := w2) (((meas_y.sub measurable_const).max measurable_const).div_const _)
    (1 / Khi) (fun s => by
      rw [abs_of_nonneg (hw20 s)]
      exact div_le_div_of_nonneg_right (max_le (by linarith [(hy s).2, hhi.1]) zero_le_one) hK2.le) τ
  haveI : IsProbabilityMeasure (nuW τ w1) := nuW_prob τ hw10 hw1i (by
    rw [integral_div, hKlo, div_self hK1.ne'])
  haveI : IsProbabilityMeasure (nuW τ w2) := nuW_prob τ hw20 hw2i (by
    rw [integral_div, hKhi, div_self hK2.ne'])
  let βs : ReportStrat (Fin 2) := ⟨betaK b lam (nuW τ w1) (nuW τ w2), betaK_markov hlam _ _⟩
  refine ⟨σs, βs, clB lo hi, clB lo hi, betaK_M (nuW_M w1) (nuW_M w2), ?_,
    post_main τ hα hlam hlh hlo hhi hKlo hKhi hK1 hK2 hbal1 hbal2 βs rfl, hbo, htrs⟩
  refine adv_of_pt D hα σs βs g hgm B hgB hσs fun s m' => ?_
  show ∫ m, dot s.1 (g m) ∂(betaK b lam (nuW τ w1) (nuW τ w2) s) ≤ _
  rw [betaK_val hlh hlam g hgm B hgB (fun m => rfl) s]
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc (0:ℝ) 1, s = binBelief t := ⟨s.1 1, hy s, (bb_coord s).symm⟩
  have hx : cl lo hi (m'.1 1) ∈ Icc lo hi := cl_mem hlh _
  show _ ≤ dot (binBelief t).1 (gW (binBelief (cl lo hi (m'.1 1))))
  rw [bb1 ht]
  rcases htan with ⟨rfl, htan⟩ | heq
  · obtain ⟨σl, hσl⟩ := (hsel (binBelief lo)).1
    obtain ⟨σh, hσh⟩ := (hsel (binBelief hi)).1
    have hBl : IsBayesOptimal D (binBelief lo) σl :=
      (bo_iff D _ _).2 fun v hv => by rw [hσl]; exact (hsel _).2 v hv
    have hBh : IsBayesOptimal D (binBelief hi) σh :=
      (bo_iff D _ _).2 fun v hv => by rw [hσh]; exact (hsel _).2 v hv
    have hT := htan σl σh hBl hBh t ht
    simp only [privPayoff, hσl, hσh] at hT
    have hq := qc_profile hsel hlo.1 hhi.2 hx ht
    simp only [sub_self, zero_mul, add_zero, one_mul]
    by_cases hbt : b < t
    · simp only [hbt, if_true, one_mul, sub_self, zero_mul, add_zero]
      rcases le_total (cl lo hi (m'.1 1)) t with h | h
      · exact hq.1 h
      · exact (hT.2 hbt.le).trans (hq.2 h)
    · simp only [hbt, if_false, zero_mul, zero_add, sub_zero, one_mul]
      rcases le_total (cl lo hi (m'.1 1)) t with h | h
      · exact (hT.1 (not_lt.1 hbt)).trans (hq.1 h)
      · exact hq.2 h
  · subst heq
    have e1 : cl lo lo (m'.1 1) = lo := le_antisymm hx.2 hx.1
    have e2 : g (binBelief t) = gW (binBelief lo) := by
      show gW (binBelief (cl lo lo _)) = _
      rw [le_antisymm (cl_mem le_rfl _).2 (cl_mem le_rfl _).1]
    rw [e1, e2]
    apply le_of_eq; ring

end adv

lemma cut_mem {V : ℝ → ℝ} {lo hi : ℝ} (hVc : ContinuousOn V (Icc lo hi))
    (hVp : ∀ x ∈ Ioo lo hi, 0 < V x) (hlt : lo < hi) : cutoffB V lo hi ∈ Icc lo hi := by
  have hVi : IntervalIntegrable V volume lo hi := hVc.intervalIntegrable_of_Icc hlt.le
  have hxVi : IntervalIntegrable (fun x => x * V x) volume lo hi :=
    (continuousOn_id.mul hVc).intervalIntegrable_of_Icc hlt.le
  have hpos : 0 < ∫ x in lo..hi, V x := intervalIntegral.intervalIntegral_pos_of_pos_on hVi hVp hlt
  unfold cutoffB; rw [if_pos hlt]
  constructor
  · rw [le_div_iff₀ hpos, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hlt.le (hVi.const_mul lo) hxVi
      (fun x hx => mul_le_mul_of_nonneg_right hx.1.le (hVp x hx).le)
  · rw [div_le_iff₀ hpos, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hlt.le hxVi (hVi.const_mul hi)
      (fun x hx => mul_le_mul_of_nonneg_right hx.2.le (hVp x hx).le)

lemma clB01 (m : Belief (Fin 2)) : clB 0 1 m = m := by
  unfold clB; rw [cl_of_mem (coord_mem m 1), bb_coord]

end BT

open BT in
theorem binary_tre_exists' (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2)))
    (dens : ℝ → ℝ) (hS : IsBinarySetting D τ dens) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (lo hi : ℝ)
    (hcase : (α ≤ 1 / 2 ∧ lo = binPrior dens ∧ hi = binPrior dens) ∨
      (1 / 2 < α ∧ α < 1 ∧ psi1_v2 (secondDeriv (binU D)) dens α lo hi = 0 ∧
        psi2_v2 (secondDeriv (binU D)) dens α lo hi = 0 ∧ 0 < lo ∧ lo < hi ∧ hi < 1) ∨
      (α = 1 ∧ lo = 0 ∧ hi = 1)) :
    IsAdviserInfo (binBelief (binPrior dens)) τ ∧
      ∃ (σs : AgentStrat D) (βs : ReportStrat (Fin 2)) (p : Belief (Fin 2) → Belief (Fin 2))
        (P : Belief (Fin 2) → Belief (Fin 2)),
        (∀ s ∈ adviserSupport τ, βs.1 s (adviserSupport τ)ᶜ = 0) ∧ IsAdversarial D τ α σs βs ∧
        IsPosterior τ α βs p ∧ (∀ m, IsBayesOptimal D (p m) (privAt D σs m)) ∧
        IsTRS D σs (trustInterval lo hi) P := by
  obtain ⟨hD, hd, hdp, hd1, hτ, -, hC2, hpos⟩ := hS
  subst hτ
  haveI := tau_prob hd hdp hd1
  have hdI : ∀ x ∈ Ioo (0:ℝ) 1, 0 < dens x := fun x hx => hdp x (Ioo_subset_Icc_self hx)
  have hdi : IntervalIntegrable dens volume 0 1 := hd.intervalIntegrable_of_Icc zero_le_one
  have hμpos : 0 < binPrior dens := by
    show 0 < ∫ x in (0:ℝ)..1, x * dens x
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (ci hd (F := fun x => x) continuousOn_id
      mem0 mem1) (fun x hx => mul_pos hx.1 (hdI x hx)) zero_lt_one
  have hμlt : binPrior dens < 1 := by
    have e : ∫ x in (0:ℝ)..1, (1 - x) * dens x = 1 - binPrior dens := by
      rw [show (fun x : ℝ => (1 - x) * dens x) = fun x => dens x - x * dens x from by
        funext x; ring, intervalIntegral.integral_sub hdi
        (ci hd (F := fun x => x) continuousOn_id mem0 mem1), hd1]; rfl
    have : 0 < ∫ x in (0:ℝ)..1, (1 - x) * dens x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (ci hd (F := fun x => 1 - x) (by fun_prop)
        mem0 mem1) (fun x hx => mul_pos (by linarith [hx.2]) (hdI x hx)) zero_lt_one
    linarith
  have hb0 : binPrior dens ∈ Icc (0:ℝ) 1 := ⟨hμpos.le, hμlt.le⟩
  have hyi : Integrable (fun s : Belief (Fin 2) => s.1 1) (binTau dens) :=
    bint meas_y 1 (fun s => by
      rw [abs_le]; constructor <;> linarith [(coord_mem s 1).1, (coord_mem s 1).2]) _
  have hinfo : IsAdviserInfo (binBelief (binPrior dens)) (binTau dens) := by
    refine ⟨inferInstance, fun ω => ?_, fun ω => ?_⟩
    · obtain rfl | rfl : ω = 0 ∨ ω = 1 := by fin_cases ω <;> simp
      · rw [bb0 hb0]; linarith
      · rw [bb1 hb0]; exact hμpos
    · obtain rfl | rfl : ω = 0 ∨ ω = 1 := by fin_cases ω <;> simp
      · rw [bb0 hb0, ← mean_eq hd hdp,
          integral_congr_ae (g := fun s => 1 - s.1 1) (Filter.Eventually.of_forall fun s => c0 s),
          integral_sub (integrable_const 1) hyi]
        simp
      · rw [bb1 hb0, mean_eq hd hdp]
  refine ⟨hinfo, ?_⟩
  rcases hcase with ⟨hαh, rfl, rfl⟩ | ⟨hα1, hα2, hp1, hp2, hlo, hlh, hhi⟩ | ⟨rfl, rfl, rfl⟩
  · -- α ≤ 1/2 : trust region {μ₀}
    set μ0 := binPrior dens
    have hK1 : 0 < ∫ s, max (μ0 - s.1 1) 0 ∂(binTau dens) := by
      rw [Klo_eq hd hdp hb0]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        (ci hd (F := fun x => μ0 - x) (by fun_prop) mem0 hb0)
        (fun x hx => mul_pos (by linarith [hx.2]) (hdI x ⟨hx.1, hx.2.trans hμlt⟩)) hμpos
    have hK2 : 0 < ∫ s, max (s.1 1 - μ0) 0 ∂(binTau dens) := by
      rw [Khi_eq hd hdp hb0]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        (ci hd (F := fun x => x - μ0) (by fun_prop) hb0 mem1)
        (fun x hx => mul_pos (by linarith [hx.1]) (hdI x ⟨hμpos.trans hx.1, hx.2⟩)) hμlt
    have hm1 : Integrable (fun s : Belief (Fin 2) => max (μ0 - s.1 1) 0) (binTau dens) :=
      bint (f := fun s : Belief (Fin 2) => max (μ0 - s.1 1) 0)
        ((measurable_const.sub meas_y).max measurable_const) 1 (fun s => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [(coord_mem s 1).1, hb0.2]) zero_le_one) _
    have hsym : ∫ s, max (s.1 1 - μ0) 0 ∂(binTau dens) = ∫ s, max (μ0 - s.1 1) 0 ∂(binTau dens) := by
      have e : ∫ s, max (s.1 1 - μ0) 0 ∂(binTau dens) =
          ∫ s, (max (μ0 - s.1 1) 0 + (s.1 1 - μ0)) ∂(binTau dens) :=
        integral_congr_ae (Filter.Eventually.of_forall fun s => by
          show max (s.1 1 - μ0) 0 = max (μ0 - s.1 1) 0 + (s.1 1 - μ0)
          rcases le_total (s.1 1) μ0 with h | h
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring)
      have e2 : ∫ s, (max (μ0 - s.1 1) 0 + (s.1 1 - μ0)) ∂(binTau dens) =
          ∫ s, max (μ0 - s.1 1) 0 ∂(binTau dens) + ∫ s, (s.1 1 - μ0) ∂(binTau dens) :=
        integral_add hm1 (hyi.sub (integrable_const μ0))
      have e3 : ∫ s, (s.1 1 - μ0) ∂(binTau dens) = ∫ s, s.1 1 ∂(binTau dens) - ∫ _s, μ0 ∂(binTau dens) :=
        integral_sub hyi (integrable_const μ0)
      rw [e, e2, e3, mean_eq hd hdp]
      simp [μ0]
    have hJ1 : ∫ s, (if μ0 < s.1 1 then s.1 1 - μ0 else 0) ∂(binTau dens) =
        ∫ s, max (s.1 1 - μ0) 0 ∂(binTau dens) :=
      integral_congr_ae (Filter.Eventually.of_forall fun s => by
        show (if μ0 < s.1 1 then s.1 1 - μ0 else 0) = max (s.1 1 - μ0) 0
        split_ifs with h
        · rw [max_eq_left (by linarith)]
        · rw [max_eq_right (by linarith [not_lt.1 h])])
    have hJ2 : ∫ s, (if μ0 < s.1 1 then 0 else μ0 - s.1 1) ∂(binTau dens) =
        ∫ s, max (μ0 - s.1 1) 0 ∂(binTau dens) :=
      integral_congr_ae (Filter.Eventually.of_forall fun s => by
        show (if μ0 < s.1 1 then 0 else μ0 - s.1 1) = max (μ0 - s.1 1) 0
        split_ifs with h
        · rw [max_eq_right (by linarith)]
        · rw [max_eq_left (by linarith [not_lt.1 h])])
    have h1α : 0 < 1 - α := by linarith
    set lam := 1 / (2 * (1 - α)) with hlamdef
    have hlam : lam ∈ Icc (0:ℝ) 1 := by
      constructor
      · positivity
      · rw [hlamdef, div_le_one (by positivity)]; linarith
    have he : (1 - α) * lam = 1 / 2 := by
      rw [hlamdef, mul_one_div, div_eq_iff (by positivity)]; ring
    have ha : α + (1 - α) * (1 - lam) = 1 / 2 := by linear_combination (-1:ℝ) * he
    exact main_gen D hD hα (b := μ0) le_rfl hb0 hb0 hlam rfl rfl hK1 hK2
      (by rw [ha, he, hJ1, hsym]) (by rw [ha, he, hJ2, hsym]) (Or.inr rfl)
  · -- 1/2 < α < 1 : interior case
    set V := secondDeriv (binU D)
    have hU'cd : ContDiffOn ℝ 1 (derivWithin (binU D) (Icc 0 1)) (Icc 0 1) :=
      hC2.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
    have hVc : ContinuousOn V (Icc 0 1) :=
      (hU'cd.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by norm_num)).continuousOn
    have hlo1 : lo ∈ Icc (0:ℝ) 1 := ⟨hlo.le, (hlh.trans hhi).le⟩
    have hhi1 : hi ∈ Icc (0:ℝ) 1 := ⟨(hlo.trans hlh).le, hhi.le⟩
    have hbI := cut_mem (hVc.mono (Icc_subset_Icc hlo.le hhi.le))
      (fun x hx => hpos x ⟨hlo.trans hx.1, hx.2.trans hhi⟩) hlh
    set b := cutoffB V lo hi
    have hb1 : b ∈ Icc (0:ℝ) 1 := ⟨hlo.le.trans hbI.1, hbI.2.trans hhi.le⟩
    have hK1 : 0 < ∫ s, max (lo - s.1 1) 0 ∂(binTau dens) := by
      rw [Klo_eq hd hdp hlo1]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        (ci hd (F := fun x => lo - x) (by fun_prop) mem0 hlo1)
        (fun x hx => mul_pos (by linarith [hx.2]) (hdI x ⟨hx.1, hx.2.trans (hlh.trans hhi)⟩)) hlo
    have hK2 : 0 < ∫ s, max (s.1 1 - hi) 0 ∂(binTau dens) := by
      rw [Khi_eq hd hdp hhi1]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        (ci hd (F := fun x => x - hi) (by fun_prop) hhi1 mem1)
        (fun x hx => mul_pos (by linarith [hx.1]) (hdI x ⟨(hlo.trans hlh).trans hx.1, hx.2⟩)) hhi
    have en1 : ∫ x in (0:ℝ)..lo, (lo - x) * dens x = -∫ x in (0:ℝ)..lo, (x - lo) * dens x := by
      rw [← intervalIntegral.integral_neg]; congr 1; funext x; ring
    have en2 : ∫ x in (0:ℝ)..b, (hi - x) * dens x = -∫ x in (0:ℝ)..b, (x - hi) * dens x := by
      rw [← intervalIntegral.integral_neg]; congr 1; funext x; ring
    have hb1' : (α + (1 - α) * (1 - 1)) * ∫ s, max (lo - s.1 1) 0 ∂(binTau dens) =
        (1 - α) * 1 * ∫ s, (if b < s.1 1 then s.1 1 - lo else 0) ∂(binTau dens) := by
      rw [Klo_eq hd hdp hlo1, Jlo_eq hd hdp hb1, en1]
      unfold psi1_v2 at hp1
      linarith
    have hb2' : (α + (1 - α) * (1 - 1)) * ∫ s, max (s.1 1 - hi) 0 ∂(binTau dens) =
        (1 - α) * 1 * ∫ s, (if b < s.1 1 then 0 else hi - s.1 1) ∂(binTau dens) := by
      rw [Khi_eq hd hdp hhi1, Jhi_eq hd hdp hb1, en2]
      unfold psi2_v2 at hp2
      linarith
    exact main_gen D hD hα hlh.le hlo1 hhi1 ⟨zero_le_one, le_rfl⟩ rfl rfl hK1 hK2 hb1' hb2'
      (Or.inl ⟨rfl, fun σl σh hσl hσh t ht =>
        binary_tangent_cutoff D hD hC2 hpos lo hi hlo hlh hhi σl σh hσl hσh t ht⟩)
  · -- α = 1 : full trust
    obtain ⟨gW, hgWm, hsel⟩ := selW D hD
    obtain ⟨σs, hσs⟩ := (lemma_2 D hD).2.2.2 (fun m => gW (clB 0 1 m))
      ⟨hgWm.comp (cont_clB 0 1).measurable, fun m => (hsel _).1⟩
    obtain ⟨hbo, htrs⟩ := trs D hsel zero_le_one le_rfl le_rfl σs hσs
    let βs : ReportStrat (Fin 2) :=
      ⟨betaK 0 0 (binTau dens) (binTau dens), betaK_markov ⟨le_rfl, zero_le_one⟩ _ _⟩
    refine ⟨σs, βs, clB 0 1, clB 0 1,
      betaK_M Measure.measure_compl_support Measure.measure_compl_support,
      fun β' => by simp [payoffV], ⟨(cont_clB 0 1).measurable, fun ω A hA => ?_⟩, hbo, htrs⟩
    simp only [clB01]
    simp [msgLaw]

end RobustTrust

open RobustTrust in
theorem solution (D : DecisionProblem (Fin 2)) (τ : Measure (Belief (Fin 2)))
    (dens : ℝ → ℝ) (hS : IsBinarySetting D τ dens) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (lo hi : ℝ)
    (hcase : (α ≤ 1 / 2 ∧ lo = binPrior dens ∧ hi = binPrior dens) ∨
      (1 / 2 < α ∧ α < 1 ∧ psi1_v2 (secondDeriv (binU D)) dens α lo hi = 0 ∧
        psi2_v2 (secondDeriv (binU D)) dens α lo hi = 0 ∧ 0 < lo ∧ lo < hi ∧ hi < 1) ∨
      (α = 1 ∧ lo = 0 ∧ hi = 1)) :
    IsAdviserInfo (binBelief (binPrior dens)) τ ∧
      ∃ (σs : AgentStrat D) (βs : ReportStrat (Fin 2)) (p : Belief (Fin 2) → Belief (Fin 2))
        (P : Belief (Fin 2) → Belief (Fin 2)),
        (∀ s ∈ adviserSupport τ, βs.1 s (adviserSupport τ)ᶜ = 0) ∧ IsAdversarial D τ α σs βs ∧
        IsPosterior τ α βs p ∧ (∀ m, IsBayesOptimal D (p m) (privAt D σs m)) ∧
        IsTRS D σs (trustInterval lo hi) P :=
  RobustTrust.binary_tre_exists' D τ dens hS α hα lo hi hcase
