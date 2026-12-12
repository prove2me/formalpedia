-- Prove2me | solution 1 for HitRunGaps.Spectral.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:50:51.514568+00:00
-- url     : https://prove2.me/submissions/cfef8f9e-523b-4a5f-b4b8-6649d79e201f

import Definitions.hex_30.hex_0e.Def_HitRunGaps_Spectral_Samplers
import Theorems.hex_2f.hex_62.Thm_HitRunGaps_Spectral_KV_width_bound
import Theorems.hex_22.hex_30.Thm_HitRunGaps_Spectral_KV_smooth_mem_H1
import Theorems.hex_c9.hex_4e.Thm_SongZhangKLS_cheeger_universal
import Theorems.hex_24.hex_12.Thm_FunctionalInequalities_exists_whitening_of_isSymmetric_readable
import Theorems.hex_4b.hex_0b.Thm_FunctionalInequalities_Covariance_operator_map_continuousLinearEquiv_readable
import Theorems.hex_5a.hex_f5.Thm_FunctionalInequalities_Covariance_inner_operator_self_pos_of_affineSupport_eq_top_readable
import Theorems.hex_a9.hex_72.Thm_brunn_minkowski_euclideanSpace

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 1000000

namespace HitRunGaps.Spectral
namespace KV31Aux

private def radial {n : ℕ} (c : Space n) (t : ℝ) (x : Space n) : Space n :=
  c + t • (x - c)

private theorem radial_continuous {n : ℕ} (c : Space n) :
    Continuous (fun p : ℝ × Space n => radial c p.1 p.2) := by
  unfold radial
  fun_prop

private theorem radial_inverse {n : ℕ} (c : Space n) {t : ℝ} (ht : t ≠ 0) (x : Space n) :
    radial c t⁻¹ (radial c t x) = x := by
  simp [radial, smul_smul, ht]

private theorem radial_lintegral {n : ℕ} (c : Space n) {t : ℝ} (ht : 0 < t)
    (g : Space n → ℝ≥0∞) :
    ∫⁻ x, g (radial c t x) = ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ y, g y := by
  unfold radial
  rw [lintegral_sub_right_eq_self (fun x => g (c + t • x)) c]
  let e : Space n ≃ᵐ Space n := (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
  calc
    ∫⁻ x, g (c + t • x) = ∫⁻ y, g (c + y) ∂(Measure.map e volume) :=
      (lintegral_map_equiv (fun y => g (c + y)) e).symm
    _ = _ := by
      change (∫⁻ y, g (c + y) ∂(Measure.map (t • ·) volume)) = _
      rw [Measure.map_addHaar_smul volume ht.ne', finrank_euclideanSpace_fin,
        abs_of_pos (inv_pos.2 (pow_pos ht _)), lintegral_smul_measure,
        lintegral_add_left_eq_self (fun y => g y) c]
      rfl

private theorem radial_set_lintegral {n : ℕ} (K : Set (Space n)) (hK : MeasurableSet K)
    (c : Space n) {t : ℝ} (ht : 0 < t) (g : Space n → ℝ≥0∞) :
    ∫⁻ x in K, g (radial c t x) =
      ENNReal.ofReal ((t ^ n)⁻¹) * ∫⁻ y in (radial c t⁻¹) ⁻¹' K, g y := by
  have hs : MeasurableSet ((radial c t⁻¹) ⁻¹' K) := hK.preimage (by unfold radial; fun_prop)
  rw [← lintegral_indicator hK, ← lintegral_indicator hs]
  have h : (fun x => K.indicator (fun y => g (radial c t y)) x) =
      fun x => ((radial c t⁻¹) ⁻¹' K).indicator g (radial c t x) := by
    funext x
    have he : radial c t x ∈ (radial c t⁻¹) ⁻¹' K ↔ x ∈ K := by
      change radial c t⁻¹ (radial c t x) ∈ K ↔ _
      rw [radial_inverse c ht.ne' x]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, indicator_of_mem (he.mpr hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (he.mp h))]
  rw [h, radial_lintegral c ht]

private theorem ae_differentiable {n : ℕ} {f : Space n → ℝ} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂(volume : Measure (Space n)), DifferentiableAt ℝ f x := by
  rw [ae_iff]
  apply measure_null_of_locally_null
  intro x _
  obtain ⟨L, U, hU, hLip⟩ := hf x
  refine ⟨{y | ¬ DifferentiableAt ℝ f y} ∩ interior U,
    inter_mem_nhdsWithin _ (interior_mem_nhds.2 hU), ?_⟩
  have hdiff := (hLip.mono interior_subset).ae_differentiableWithinAt_of_mem (μ := volume)
  rw [ae_iff] at hdiff
  refine measure_mono_null ?_ hdiff
  intro y hy
  simp only [mem_inter_iff, mem_ofPred_eq] at hy ⊢
  intro h
  exact hy.1 ((h hy.2).differentiableAt (isOpen_interior.mem_nhds hy.2))

private theorem radial_quasiMeasurePreserving {n : ℕ} (c : Space n) {t : ℝ} (ht : t ≠ 0) :
    Measure.QuasiMeasurePreserving (radial c t) volume volume := by
  have h := (quasiMeasurePreserving_add_left volume c).comp
    ((Measure.quasiMeasurePreserving_smul (volume : Measure (Space n)) ht).comp
      (quasiMeasurePreserving_add_left volume (-c)))
  convert h using 1
  funext x
  simp only [radial, Function.comp_apply]
  rw [sub_eq_add_neg, add_comm x (-c)]

private theorem ae_radial_differentiable {n : ℕ} {f : Space n → ℝ} (hf : LocallyLipschitz f)
    (c : Space n) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ t ∂(volume.restrict (Ioc a 1)),
      DifferentiableAt ℝ f (radial c t x) := by
  let ν : Measure ℝ := volume.restrict (Ioc a 1)
  have hp : MeasurableSet {p : ℝ × Space n | DifferentiableAt ℝ f (radial c p.1 p.2)} :=
    (measurableSet_of_differentiableAt ℝ f).preimage (radial_continuous c).measurable
  have htp : ∀ᵐ p ∂ν.prod volume, DifferentiableAt ℝ f (radial c p.1 p.2) := by
    apply (Measure.ae_prod_iff_ae_ae hp).mpr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc a 1)
      measurableSet_Ioc] with t ht
    exact (radial_quasiMeasurePreserving c (ha.trans ht.1).ne').ae (ae_differentiable hf)
  have hp' : MeasurableSet {p : Space n × ℝ | DifferentiableAt ℝ f (radial c p.2 p.1)} :=
    hp.preimage measurable_swap
  have hprod : ∀ᵐ p ∂(volume : Measure (Space n)).prod ν,
      DifferentiableAt ℝ f (radial c p.2 p.1) := by
    rw [← Measure.prod_swap (μ := ν) (ν := volume)]
    exact (ae_map_iff measurable_swap.aemeasurable hp').mpr htp
  exact Measure.ae_ae_of_ae_prod (p := fun p : Space n × ℝ =>
    DifferentiableAt ℝ f (radial c p.2 p.1)) hprod

private theorem radial_ftc {n : ℕ} {f : Space n → ℝ} (hf : LocallyLipschitz f)
    (c : Space n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᵐ x ∂(volume : Measure (Space n)),
      ENNReal.ofReal |f x - f (radial c a x)| ≤
        ∫⁻ t in Ioc a 1, ENNReal.ofReal (‖x - c‖ * ‖fderiv ℝ f (radial c t x)‖) := by
  filter_upwards [ae_radial_differentiable hf c ha] with x hdiff
  let g : ℝ → ℝ := fun t => f (radial c t x)
  have hrad : LocallyLipschitz (fun t : ℝ => radial c t x) := by
    let T : ℝ →L[ℝ] Space n := (ContinuousLinearMap.id ℝ ℝ).smulRight (x - c)
    have h : LipschitzWith ‖T‖₊ (fun t : ℝ => radial c t x) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      change dist (c + T u) (c + T v) ≤ _
      rw [dist_add_left]
      exact T.lipschitz.dist_le_mul _ _
    exact h.locallyLipschitz
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (s := uIcc a 1) isCompact_uIcc (hf.comp hrad).locallyLipschitzOn
  have hAC : AbsolutelyContinuousOnInterval g a 1 := hL.absolutelyContinuousOnInterval
  have hint := hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ha1] at hint
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).mp hAC.intervalIntegrable_deriv
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc a 1),
      ENNReal.ofReal |deriv g t| ≤ ENNReal.ofReal (‖x - c‖ * ‖fderiv ℝ f (radial c t x)‖) := by
    filter_upwards [hdiff] with t ht
    have hd : HasDerivAt (fun s : ℝ => radial c s x) (x - c) t := by
      simpa [radial] using ((hasDerivAt_id t).smul_const (x - c)).const_add c
    have hderiv : HasDerivAt g (fderiv ℝ f (radial c t x) (x - c)) t :=
      ht.hasFDerivAt.comp_hasDerivAt t hd
    rw [hderiv.deriv]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.norm_eq_abs, mul_comm]
    exact (fderiv ℝ f (radial c t x)).le_opNorm (x - c)
  have hright : g 1 = f x := by simp [g, radial]
  rw [← hright, ← show g a = f (radial c a x) from rfl, ← hint]
  calc
    ENNReal.ofReal |∫ t in Ioc a 1, deriv g t| ≤
        ENNReal.ofReal (∫ t in Ioc a 1, |deriv g t|) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f := deriv g)
        (μ := volume.restrict (Ioc a 1)))
    _ = ∫⁻ t in Ioc a 1, ENNReal.ofReal |deriv g t| :=
      ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun t => abs_nonneg (deriv g t))
    _ ≤ _ := lintegral_mono_ae hbound

/-- Convexity transports the inscribed ball to each point on the radial segment. -/
private theorem radial_ball {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K)
    {c x : Space n} {r t : ℝ} (hB : Metric.ball c r ⊆ K) (hx : x ∈ K)
    (ht : t ∈ Icc (0 : ℝ) 1) : Metric.ball (radial c t x) (r * (1 - t)) ⊆ interior K := by
  refine interior_maximal ?_ Metric.isOpen_ball
  intro y hy
  have ht' : t < 1 := lt_of_le_of_ne ht.2 (fun e => by simp [e] at hy)
  have hs : 0 < 1 - t := sub_pos.mpr ht'
  let w := c + (1 - t)⁻¹ • (y - radial c t x)
  have hw : w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖c + (1 - t)⁻¹ • (y - radial c t x) - c‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      inv_mul_lt_iff₀ hs]
    simpa [Metric.mem_ball, dist_eq_norm, mul_comm r] using hy
  have hy_eq : t • x + (1 - t) • w = y := by
    have hc : t • x + (1 - t) • c = radial c t x := by
      simp only [radial, smul_sub, sub_smul, one_smul]
      abel
    rw [show w = c + (1 - t)⁻¹ • (y - radial c t x) from rfl, smul_add, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul, ← add_assoc, hc]
    abel
  rw [← hy_eq]
  exact hK hx (hB hw) ht.1 hs.le (by ring)

private theorem radial_distance {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K)
    (hfr : (frontier K).Nonempty) {c x : Space n} {r t : ℝ}
    (hB : Metric.ball c r ⊆ K) (hx : x ∈ K) (ht : t ∈ Icc (0 : ℝ) 1) :
    r * (1 - t) ≤ boundaryDistance K (radial c t x) := by
  refine (Metric.le_infDist hfr).mpr fun y hy => le_of_not_gt fun h => ?_
  have hm := radial_ball hK hB hx ht (show y ∈ Metric.ball (radial c t x) _ by
    rw [Metric.mem_ball, dist_comm]; exact h)
  exact Set.disjoint_left.mp disjoint_interior_frontier hm hy

private theorem radial_mem {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K)
    {c x : Space n} (hc : c ∈ K) (hx : x ∈ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radial c t x ∈ K := by
  have eq : radial c t x = t • x + (1 - t) • c := by
    unfold radial
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [eq]
  exact hK hx hc ht.1 (sub_nonneg.mpr ht.2) (by ring)

private theorem radial_weighted {n : ℕ} {K : Set (Space n)} (hKm : MeasurableSet K)
    (hK : Convex ℝ K) (hfr : (frontier K).Nonempty) {c : Space n} {r D a : ℝ}
    (hr : 0 < r) (hB : Metric.ball c r ⊆ K) (hD : ∀ x ∈ K, ‖x - c‖ ≤ D)
    (ha : 0 < a) (ha1 : a ≤ 1) (haPow : 1 / 2 ≤ a ^ n) {f : Space n → ℝ}
    (hf : LocallyLipschitz f) :
    ∫⁻ x in K, ENNReal.ofReal |f x - f (radial c a x)| ≤
      ENNReal.ofReal (2 * D / r) *
        ∫⁻ y in K, ENNReal.ofReal (boundaryDistance K y * ‖fderiv ℝ f y‖) := by
  let g := fun y => ENNReal.ofReal ‖fderiv ℝ f y‖
  have hg : Measurable g := (measurable_fderiv ℝ f).norm.ennreal_ofReal
  have hc : c ∈ K := hB (Metric.mem_ball_self hr)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD c hc)
  let Kt := fun t : ℝ => (radial c t⁻¹) ⁻¹' K
  have hKt : ∀ t, MeasurableSet (Kt t) := fun t => hKm.preimage (by unfold radial; fun_prop)
  let H := fun t => (Kt t).indicator g
  have hH : Measurable (Function.uncurry H) := by
    change Measurable (fun p : ℝ × Space n => (Kt p.1).indicator g p.2)
    simp only [indicator]
    apply Measurable.ite _ (hg.comp measurable_snd) measurable_const
    exact hKm.preimage ((radial_continuous c).measurable.comp
      (measurable_fst.inv.prodMk measurable_snd))
  have hcomp : Measurable (Function.uncurry (fun (x : Space n) (t : ℝ) => g (radial c t x))) :=
    hg.comp ((radial_continuous c).measurable.comp measurable_swap)
  have hpoint : ∀ᵐ x ∂volume.restrict K,
      ENNReal.ofReal |f x - f (radial c a x)| ≤
        ENNReal.ofReal D * ∫⁻ t in Ioc a 1, g (radial c t x) := by
    filter_upwards [ae_restrict_of_ae (radial_ftc hf c ha ha1), ae_restrict_mem hKm] with x hx hmem
    refine hx.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    change ENNReal.ofReal (‖x - c‖ * ‖fderiv ℝ f (radial c t x)‖) ≤
      ENNReal.ofReal D * g (radial c t x)
    rw [ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hD x hmem)) _
  have hchange : ∀ t ∈ Ioc a 1,
      ∫⁻ x in K, g (radial c t x) ≤ 2 * ∫⁻ y, H t y := by
    intro t ht
    have ht0 := ha.trans ht.1
    rw [radial_set_lintegral K hKm c ht0 g, ← lintegral_indicator (hKt t)]
    apply mul_le_mul_left
    have hlow : 1 / 2 ≤ t ^ n := haPow.trans (pow_le_pow_left₀ ha.le ht.1.le n)
    have hinv : (t ^ n)⁻¹ ≤ (2 : ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ (pow_pos ht0 n)]
      linarith
    exact ENNReal.ofReal_le_ofReal hinv |>.trans_eq (by norm_num)
  have hsub : ∀ t ∈ Ioc a 1, ∀ y ∈ Kt t,
      y ∈ K ∧ t ∈ Icc (1 - boundaryDistance K y / r) 1 := by
    intro t ht y hy
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨(ha.trans ht.1).le, ht.2⟩
    have hInv : radial c t (radial c t⁻¹ y) = y := by
      simpa [inv_inv] using radial_inverse c (inv_ne_zero (ha.trans ht.1).ne') y
    rw [← hInv]
    refine ⟨radial_mem hK hc hy ht', ?_, ht.2⟩
    have hδ := radial_distance hK hfr hB hy ht'
    have hδ' : 1 - t ≤ boundaryDistance K (radial c t (radial c t⁻¹ y)) / r :=
      (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hδ)
    linarith
  have htime : ∀ y, ∫⁻ t in Ioc a 1, H t y ≤
      K.indicator (fun y => ENNReal.ofReal (boundaryDistance K y / r) * g y) y := by
    intro y
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      let I := Icc (1 - boundaryDistance K y / r) 1
      calc
        ∫⁻ t in Ioc a 1, H t y ≤ ∫⁻ t in Ioc a 1, I.indicator (fun _ => g y) t := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          by_cases h : y ∈ Kt t
          · rw [show H t y = g y from indicator_of_mem h g, indicator_of_mem (hsub t ht y h).2]
          · rw [show H t y = 0 from indicator_of_notMem h g]; exact zero_le
        _ ≤ ∫⁻ t, I.indicator (fun _ => g y) t := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = _ := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]
          congr 2
          ring
    · rw [indicator_of_notMem hy]
      calc
        ∫⁻ t in Ioc a 1, H t y = ∫⁻ _t in Ioc a 1, (0 : ℝ≥0∞) := by
          apply setLIntegral_congr_fun measurableSet_Ioc
          intro t ht
          exact indicator_of_notMem (fun h => hy (hsub t ht y h).1) g
        _ ≤ 0 := by simp
  calc
    _ ≤ ∫⁻ x in K, ENNReal.ofReal D * ∫⁻ t in Ioc a 1, g (radial c t x) :=
      lintegral_mono_ae hpoint
    _ = ENNReal.ofReal D * ∫⁻ t in Ioc a 1, ∫⁻ x in K, g (radial c t x) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap hcomp.aemeasurable]
    _ ≤ ENNReal.ofReal D * (2 * ∫⁻ y, ∫⁻ t in Ioc a 1, H t y) := by
      apply mul_le_mul_right
      calc
        _ ≤ ∫⁻ t in Ioc a 1, 2 * ∫⁻ y, H t y := setLIntegral_mono' measurableSet_Ioc hchange
        _ = _ := by rw [lintegral_const_mul' _ _ (by simp), lintegral_lintegral_swap hH.aemeasurable]
    _ ≤ ENNReal.ofReal D * (2 * ∫⁻ y in K, ENNReal.ofReal (boundaryDistance K y / r) * g y) := by
      rw [← lintegral_indicator hKm]
      exact mul_le_mul_right (mul_le_mul_right (lintegral_mono htime) _) _
    _ = _ := by
      have eq : (fun y => ENNReal.ofReal (boundaryDistance K y / r) * g y) = fun y =>
          ENNReal.ofReal r⁻¹ * ENNReal.ofReal (boundaryDistance K y * ‖fderiv ℝ f y‖) := by
        funext y
        dsimp only [g]
        have hδ : 0 ≤ boundaryDistance K y := Metric.infDist_nonneg
        rw [← ENNReal.ofReal_mul (div_nonneg hδ hr.le),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
        congr 1
        ring
      have hcoeff : ENNReal.ofReal D * 2 * ENNReal.ofReal r⁻¹ = ENNReal.ofReal (2 * D / r) := by
        calc
          _ = (ENNReal.ofReal D * ENNReal.ofReal 2) * ENNReal.ofReal r⁻¹ := by norm_num
          _ = _ := by
            rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (mul_nonneg hD0 (by norm_num))]
            congr 1
            ring
      rw [eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
        hcoeff]

private theorem restrict_interior {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K) :
    (volume : Measure (Space n)).restrict K = volume.restrict (interior K) := by
  apply Measure.restrict_congr_set
  have hfr : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ frontier K :=
    ae_iff.mpr (by simpa using hK.addHaar_frontier volume)
  filter_upwards [hfr] with x hx
  exact propext ⟨fun h => by
    by_contra h'
    exact hx ⟨subset_closure h, h'⟩, fun h => interior_subset h⟩

private theorem frontier_interior {n : ℕ} {K : Set (Space n)} (hK : Convex ℝ K)
    (hne : (interior K).Nonempty) : frontier (interior K) = frontier K := by
  simp only [frontier, hK.closure_interior_eq_closure_of_nonempty_interior hne, interior_interior]

private theorem exists_radial_parameter {n : ℕ} (hn : 0 < n) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 1 / 2 ≤ a ^ n ∧ 1 - a = 1 / (2 * (n : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let d : ℝ := 1 / (2 * (n : ℝ))
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - d, by linarith, by linarith, ?_, by dsimp [d]; ring⟩
  have h := one_add_mul_le_pow (a := -d) (by linarith) n
  have hnd : (n : ℝ) * -d = -(1 / 2) := by dsimp [d]; field_simp
  rw [hnd] at h
  simp only [← sub_eq_add_neg] at h
  linarith

private theorem radial_core {n : ℕ} {K : Set (Space n)} (hKm : MeasurableSet K)
    (hK : Convex ℝ K) (hfr : (frontier K).Nonempty) {c : Space n} {r a : ℝ}
    (hr : 0 < r) (hB : Metric.ball c r ⊆ K) (ha : 0 < a) (ha1 : a ≤ 1)
    (haPow : 1 / 2 ≤ a ^ n) (haEq : 1 - a = 1 / (2 * (n : ℝ))) (hn : 0 < n)
    (f : Space n → ℝ) :
    ∫⁻ x in K, ENNReal.ofReal ‖fderiv ℝ f (radial c a x)‖ ≤
      ENNReal.ofReal (4 * (n : ℝ) / r) *
        ∫⁻ y in K, ENNReal.ofReal (boundaryDistance K y * ‖fderiv ℝ f y‖) := by
  let S := (radial c a⁻¹) ⁻¹' K
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, ha1⟩
  have hc : c ∈ K := hB (Metric.mem_ball_self hr)
  have hinv (y : Space n) : radial c a (radial c a⁻¹ y) = y := by
    simpa [inv_inv] using radial_inverse c (inv_ne_zero ha.ne') y
  have hS : S ⊆ K := fun y hy => hinv y ▸ radial_mem hK hc hy ha'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ (y : Space n) (hy : y ∈ S) : r / (2 * (n : ℝ)) ≤ boundaryDistance K y := by
    have h := radial_distance hK hfr hB hy ha'
    rw [haEq, hinv] at h
    simpa [div_eq_mul_inv] using h
  have hSm : MeasurableSet S := hKm.preimage (by unfold radial; fun_prop)
  have hbound : ∀ y ∈ S, ENNReal.ofReal ‖fderiv ℝ f y‖ ≤
      ENNReal.ofReal (2 * (n : ℝ) / r) *
        ENNReal.ofReal (boundaryDistance K y * ‖fderiv ℝ f y‖) := by
    intro y hy
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hscale : 1 ≤ 2 * (n : ℝ) / r * boundaryDistance K y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr, one_mul]
      have := (div_le_iff₀ (show 0 < 2 * (n : ℝ) by positivity)).mp (hδ y hy)
      simpa [mul_comm] using this
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hscale
  have hfac : ENNReal.ofReal ((a ^ n)⁻¹) ≤ 2 := by
    have h : (a ^ n)⁻¹ ≤ (2 : ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ (pow_pos ha n)]
      linarith
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (by norm_num)
  have heq : (2 : ℝ≥0∞) * ENNReal.ofReal (2 * (n : ℝ) / r) =
      ENNReal.ofReal (4 * (n : ℝ) / r) := by
    calc
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (2 * (n : ℝ) / r) := by norm_num
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [radial_set_lintegral K hKm c ha (fun y => ENNReal.ofReal ‖fderiv ℝ f y‖)]
  calc
    _ ≤ 2 * ∫⁻ y in S, ENNReal.ofReal ‖fderiv ℝ f y‖ := mul_le_mul_left hfac _
    _ ≤ 2 * ∫⁻ y in S, ENNReal.ofReal (2 * (n : ℝ) / r) *
        ENNReal.ofReal (boundaryDistance K y * ‖fderiv ℝ f y‖) :=
      mul_le_mul_right (setLIntegral_mono' hSm hbound) _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, heq]
      apply mul_le_mul_right
      exact lintegral_mono_set hS


private def lowerEnvelope {n : ℕ} (f : Space n → ℝ) (e : ℝ) (x : Space n) : ℝ :=
  sInf ((fun y => f (x + y)) '' Metric.closedBall 0 e)

private theorem lowerEnvelope_continuous {n : ℕ} {f : Space n → ℝ} (hf : Continuous f) (e : ℝ) :
    Continuous (lowerEnvelope f e) := by
  exact (isCompact_closedBall (0 : Space n) e).continuous_sInf (by fun_prop)

private theorem lowerEnvelope_min {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    {e : ℝ} (he : 0 ≤ e) (x : Space n) :
    ∃ u ∈ Metric.closedBall (0 : Space n) e,
      lowerEnvelope f e x = f (x + u) ∧ ∀ v ∈ Metric.closedBall (0 : Space n) e,
        f (x + u) ≤ f (x + v) := by
  apply (isCompact_closedBall (0 : Space n) e).exists_sInf_image_eq_and_le
    ⟨0, Metric.mem_closedBall_self he⟩
  exact (hf.comp (continuous_const.add continuous_id)).continuousOn

private theorem lowerEnvelope_le {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    {e : ℝ} (he : 0 ≤ e) (x : Space n) : lowerEnvelope f e x ≤ f x := by
  obtain ⟨u, _, hu, hmin⟩ := lowerEnvelope_min hf he x
  rw [hu]
  simpa using hmin 0 (Metric.mem_closedBall_self he)

private theorem sublevel_expansion_le {n : ℕ} {f : Space n → ℝ} (hf : Continuous f)
    (μ : Measure (Space n)) [IsProbabilityMeasure μ] (z : ℝ) {e : ℝ} (he : 0 < e) :
    let A := {x | f x ≤ z}
    (μ (A + e • Metric.closedBall (0 : Space n) 1) - μ A) / ENNReal.ofReal e ≤
      μ {x | lowerEnvelope f e x ≤ z ∧ z < f x} / ENNReal.ofReal e := by
  intro A
  have hsub : A + e • Metric.closedBall (0 : Space n) 1 ⊆
      {x | lowerEnvelope f e x ≤ z} := by
    intro x hx
    rcases hx with ⟨y, hy, v, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨u, _, hu, hmin⟩ := lowerEnvelope_min hf he.le (y + e • w)
    have hw' : -(e • w) ∈ Metric.closedBall (0 : Space n) e := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg he.le]
      have : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      simpa using mul_le_mul_of_nonneg_left this he.le
    change lowerEnvelope f e (y + e • w) ≤ z
    rw [hu]
    have h := hmin (-(e • w)) hw'
    have hy' : f y ≤ z := hy
    simpa using h.trans (by simpa using hy' : f ((y + e • w) + -(e • w)) ≤ z)
  have hAsub : A ⊆ {x | lowerEnvelope f e x ≤ z} := fun x hx =>
    (lowerEnvelope_le hf he.le x).trans hx
  have hS : MeasurableSet {x | lowerEnvelope f e x ≤ z} :=
    measurableSet_le (lowerEnvelope_continuous hf e).measurable measurable_const
  have hA : MeasurableSet A := measurableSet_le hf.measurable measurable_const
  have hdiff : {x | lowerEnvelope f e x ≤ z ∧ z < f x} = {x | lowerEnvelope f e x ≤ z} \ A := by
    ext x
    simp [A, not_le]
  rw [hdiff, measure_sdiff hAsub hA.nullMeasurableSet (measure_ne_top μ A)]
  gcongr

private theorem threshold_measure_measurable {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {g f : Space n → ℝ} (hg : Measurable g) (hf : Measurable f) :
    Measurable fun z : ℝ => μ {x | g x ≤ z ∧ z < f x} := by
  let S : Set (ℝ × Space n) := { p | g p.2 ≤ p.1 ∧ p.1 < f p.2 }
  have hS : MeasurableSet S :=
    (measurableSet_le (hg.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (hf.comp measurable_snd))
  exact measurable_measure_prodMk_left hS

/-- Integrating the mass between two levels gives the integral of their difference. -/
private theorem threshold_integral {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {g f : Space n → ℝ} (hg : Measurable g) (hf : Measurable f) :
    (∫⁻ z : ℝ, μ {x | g x ≤ z ∧ z < f x}) = ∫⁻ x, ENNReal.ofReal (f x - g x) ∂μ := by
  let F : ℝ → Space n → ℝ≥0∞ := fun z x =>
    ({y | g y ≤ z ∧ z < f y} : Set (Space n)).indicator (fun _ => 1) x
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (fun p : ℝ × Space n =>
      ({y | g y ≤ p.1 ∧ p.1 < f y} : Set (Space n)).indicator (fun _ => (1 : ℝ≥0∞)) p.2)
    simp only [indicator]
    exact Measurable.ite
      ((measurableSet_le (hg.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (hf.comp measurable_snd))) measurable_const measurable_const
  have hlevel (z : ℝ) : (∫⁻ x, F z x ∂μ) = μ {x | g x ≤ z ∧ z < f x} := by
    unfold F
    have hs : MeasurableSet {x | g x ≤ z ∧ z < f x} :=
      (measurableSet_le hg measurable_const).inter (measurableSet_lt measurable_const hf)
    rw [lintegral_indicator hs, setLIntegral_one]
  have hv (x : Space n) : (∫⁻ z, F z x) = ENNReal.ofReal (f x - g x) := by
    change (∫⁻ z : ℝ, ({y | g y ≤ z ∧ z < f y} : Set (Space n)).indicator
      (fun _ => (1 : ℝ≥0∞)) x) = _
    have eq : (fun z : ℝ => ({y | g y ≤ z ∧ z < f y} : Set (Space n)).indicator
        (fun _ => (1 : ℝ≥0∞)) x) = (Ico (g x) (f x)).indicator (fun _ => 1) := by
      funext z
      rfl
    rw [eq, lintegral_indicator measurableSet_Ico, setLIntegral_one, Real.volume_Ico]
  simp_rw [← hlevel]
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  exact lintegral_congr hv

private theorem lowerEnvelope_diff_le {n : ℕ} {f : Space n → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {e : ℝ} (he : 0 < e) (x : Space n) :
    (f x - lowerEnvelope f e x) / e ≤ L := by
  obtain ⟨u, hu, hmin, _⟩ := lowerEnvelope_min hf.continuous he.le x
  rw [div_le_iff₀ he, hmin]
  have hu' : ‖u‖ ≤ e := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  calc
    f x - f (x + u) ≤ |f (x + u) - f x| := by simpa only [neg_sub] using neg_le_abs (f (x + u) - f x)
    _ ≤ (L : ℝ) * ‖u‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (x + u) x
    _ ≤ (L : ℝ) * e := by gcongr

private theorem lowerEnvelope_derivative_le {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (hf : Continuous f) (hx : DifferentiableAt ℝ f x) {b : ℝ} (hb : 0 < b) :
    ∃ d > 0, ∀ e : ℝ, 0 < e → e < d →
      (f x - lowerEnvelope f e x) / e ≤ ‖fderiv ℝ f x‖ + b := by
  obtain ⟨d, hd, hsmall⟩ := Metric.mem_nhds_iff.mp (hx.hasFDerivAt.isLittleO.bound hb)
  refine ⟨d, hd, fun e he he' => ?_⟩
  obtain ⟨u, hu, hmin, _⟩ := lowerEnvelope_min hf he.le x
  have hu' : ‖u‖ ≤ e := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hxu : x + u ∈ Metric.ball x d := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hu'.trans_lt he'
  have hrem : |f (x + u) - f x - fderiv ℝ f x u| ≤ b * ‖u‖ := by
    simpa [Real.norm_eq_abs] using hsmall hxu
  have hlin := (fderiv ℝ f x).le_opNorm u
  have heq : f x - f (x + u) =
      -(f (x + u) - f x - fderiv ℝ f x u) + -(fderiv ℝ f x u) := by ring
  rw [div_le_iff₀ he, hmin, heq]
  have hs : -(f (x + u) - f x - fderiv ℝ f x u) ≤ b * ‖u‖ := (neg_le_abs _).trans hrem
  have ht : -(fderiv ℝ f x u) ≤ ‖fderiv ℝ f x‖ * ‖u‖ :=
    (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hlin)
  have hmul : (‖fderiv ℝ f x‖ + b) * ‖u‖ ≤ (‖fderiv ℝ f x‖ + b) * e := by
    gcongr
  linarith


private theorem cheeger_layercake {n : ℕ} {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    {f : Space n → ℝ} (hf : Continuous f) (B : ℝ)
    (hB : ∀ᵐ x ∂μ, |f x| ≤ B) :
    ∃ m : ℝ, (∫⁻ x, ENNReal.ofReal |f x - m| ∂μ) =
      ∫⁻ z : ℝ, min (μ {x | f x ≤ z}) (1 - μ {x | f x ≤ z}) := by
  let A := fun z : ℝ => {x : Space n | f x ≤ z}
  have hA (z : ℝ) : MeasurableSet (A z) := measurableSet_le hf.measurable measurable_const
  have hmono : Monotone A := fun a b hab x hx => hx.trans hab
  let S := {z : ℝ | (1 / 2 : ℝ≥0∞) ≤ μ (A z)}
  let m := sInf S
  have hS : S.Nonempty := by
    refine ⟨B, ?_⟩
    have h := (measure_congr (eventuallyEq_univ.mpr (hB.mono fun x hx =>
      (show x ∈ A B from (le_abs_self _).trans hx))) : μ (A B) = μ univ)
    change 1 / 2 ≤ μ (A B)
    rw [h, measure_univ]
    norm_num
  have hlow : BddBelow S := by
    refine ⟨-B, ?_⟩
    intro z hz
    by_contra! h
    have hnull : μ (A z) = 0 := by
      apply measure_mono_null (t := {x | ¬ |f x| ≤ B}) _ (ae_iff.mp hB)
      exact fun x hx hh => (not_lt_of_ge ((abs_le.mp hh).1.trans hx)) h
    change (1 / 2 : ℝ≥0∞) ≤ μ (A z) at hz
    rw [hnull] at hz
    norm_num at hz
  have hlt (z : ℝ) (hz : z < m) : μ (A z) < 1 / 2 :=
    lt_of_not_ge fun h => (not_le_of_gt hz) (csInf_le hlow h)
  have hgt (z : ℝ) (hz : m < z) : (1 / 2 : ℝ≥0∞) ≤ μ (A z) := by
    obtain ⟨t, ht, htz⟩ := exists_lt_of_csInf_lt hS hz
    exact ht.trans (measure_mono (hmono htz.le))
  have hcompl (z : ℝ) : μ (A z)ᶜ = 1 - μ (A z) := by
    rw [measure_compl (hA z) (measure_ne_top _ _), measure_univ]
  have hsplit : ∀ᵐ z : ℝ, min (μ (A z)) (1 - μ (A z)) =
      μ {x | f x ≤ z ∧ z < m} + μ {x | m ≤ z ∧ z < f x} := by
    have hne : ∀ᵐ z : ℝ, z ≠ m := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · have hmin : μ (A z) ≤ 1 - μ (A z) := by
        refine (hlt z h).le.trans ?_
        apply ENNReal.le_sub_of_add_le_right (measure_ne_top _ _)
        calc (1 / 2 : ℝ≥0∞) + μ (A z) ≤ 1 / 2 + 1 / 2 := add_le_add le_rfl (hlt z h).le
          _ = 1 := by
            simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
              ENNReal.ofReal_ofNat] using (show ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 by
                rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
      rw [min_eq_left hmin]
      simp [A, h, not_le_of_gt h]
    · have hmin : 1 - μ (A z) ≤ μ (A z) := by
        refine le_trans (tsub_le_tsub_left (hgt z h) (1 : ℝ≥0∞)) ?_
        exact (show (1 : ℝ≥0∞) - 1 / 2 ≤ 1 / 2 by norm_num).trans (hgt z h)
      rw [min_eq_right hmin, ← hcompl]
      have hset : (A z)ᶜ = {x | z < f x} := by
        ext x; simp [A, not_le]
      simp [hset, h.le, not_lt_of_ge h.le]
  refine ⟨m, ?_⟩
  rw [lintegral_congr_ae hsplit, lintegral_add_left
    (threshold_measure_measurable μ hf.measurable measurable_const)]
  rw [threshold_integral μ hf.measurable measurable_const,
    threshold_integral μ measurable_const hf.measurable]
  have hmeas : Measurable (fun x => ENNReal.ofReal (m - f x)) := by fun_prop
  rw [← lintegral_add_left hmeas]
  apply lintegral_congr
  intro x
  by_cases hx : f x ≤ m
  · rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hx), add_zero]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx)),
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge hx)), zero_add]

private theorem threshold_cheeger {n : ℕ} (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 0 < C) (hψ : SongZhangKLS.cheegerPsi μ ≤ ENNReal.ofReal C)
    {A : Set (Space n)} (hA : MeasurableSet A) :
    min (μ A) (1 - μ A) ≤ ENNReal.ofReal C * SongZhangKLS.outerBoundary μ A := by
  by_cases h0 : μ A = 0
  · simp [h0]
  by_cases h1 : μ A = 1
  · simp [h1]
  have hle : μ A ≤ 1 := prob_le_one
  have h := le_iSup₂ (f := fun (A : Set (Space n)) (_ : MeasurableSet A ∧ 0 < μ A ∧ μ A < 1) =>
    min (μ A) (1 - μ A) / SongZhangKLS.outerBoundary μ A) A
      ⟨hA, pos_iff_ne_zero.mpr h0, lt_of_le_of_ne hle h1⟩
  have h' := h.trans hψ
  exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr (ENNReal.ofReal_pos.mpr hC).ne')).mp h'

private theorem cheeger_lipschitz {n : ℕ} {μ : Measure (Space n)} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) {C : ℝ} (hC : 0 < C) (hψ : SongZhangKLS.cheegerPsi μ ≤ ENNReal.ofReal C)
    {f : Space n → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (B : ℝ) (hB : ∀ᵐ x ∂μ, |f x| ≤ B) :
    ∃ m : ℝ, (∫⁻ x, ENNReal.ofReal |f x - m| ∂μ) ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ f x‖ ∂μ := by
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he0' : Tendsto e atTop (𝓝[>] 0) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨he0, tendsto_principal.mpr (Eventually.of_forall he)⟩
  let v := fun k (z : ℝ) => μ {x | lowerEnvelope f (e k) x ≤ z ∧ z < f x} / ENNReal.ofReal (e k)
  have hv (k : ℕ) : Measurable (v k) :=
    (threshold_measure_measurable μ (lowerEnvelope_continuous hf.continuous _).measurable
      hf.continuous.measurable).div_const _
  let q := fun k (x : Space n) => ENNReal.ofReal ((f x - lowerEnvelope f (e k) x) / e k)
  have hq (k : ℕ) : Measurable (q k) :=
    ((hf.continuous.sub (lowerEnvelope_continuous hf.continuous _)).measurable.div_const _).ennreal_ofReal
  have hqv (k : ℕ) : ∫⁻ z : ℝ, v k z = ∫⁻ x, q k x ∂μ := by
    simp only [v, q, div_eq_mul_inv]
    simp_rw [mul_comm _ (ENNReal.ofReal (e k))⁻¹]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (he k)).ne'),
      threshold_integral μ (lowerEnvelope_continuous hf.continuous _).measurable hf.continuous.measurable]
    simp_rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (he k), div_eq_mul_inv,
      mul_comm _ (ENNReal.ofReal (e k))⁻¹]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (he k)).ne')]
  have hqd : ∀ᵐ x ∂μ, limsup (fun k => q k x) atTop ≤ ENNReal.ofReal ‖fderiv ℝ f x‖ := by
    filter_upwards [hac.ae_le (hf.ae_differentiableAt (μ := volume))] with x hx
    apply ENNReal.le_of_forall_pos_le_add
    intro b hb _
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    obtain ⟨d, hd, hdx⟩ := lowerEnvelope_derivative_le hf.continuous hx hb'
    have hlim : limsup (fun k => q k x) atTop ≤ ENNReal.ofReal (‖fderiv ℝ f x‖ + b) := by
      apply limsup_le_of_le (by isBoundedDefault)
      filter_upwards [he0.eventually (gt_mem_nhds hd)] with k hk
      exact ENNReal.ofReal_le_ofReal (hdx _ (he k) hk)
    rwa [ENNReal.ofReal_add (norm_nonneg _) b.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hlim
  obtain ⟨m, hm⟩ := cheeger_layercake (μ := μ) hf.continuous B hB
  refine ⟨m, ?_⟩
  rw [hm]
  calc
    _ ≤ ∫⁻ z : ℝ, liminf (fun k => ENNReal.ofReal C * v k z) atTop := by
      apply lintegral_mono
      intro z
      let A := {x : Space n | f x ≤ z}
      have hA : MeasurableSet A := measurableSet_le hf.continuous.measurable measurable_const
      have h₁ := threshold_cheeger μ hC hψ hA
      have h₂ : SongZhangKLS.outerBoundary μ A ≤ liminf (fun k => v k z) atTop := by
        unfold SongZhangKLS.outerBoundary
        refine (he0'.liminf_le_liminf_comp (u := fun r =>
          (μ (A + r • Metric.closedBall (0 : Space n) 1) - μ A) / ENNReal.ofReal r)).trans ?_
        exact liminf_le_liminf
          (Eventually.of_forall fun k => sublevel_expansion_le hf.continuous μ z (he k))
          (by isBoundedDefault) (by isBoundedDefault)
      change min (μ A) (1 - μ A) ≤ liminf (fun k => ENNReal.ofReal C * v k z) atTop
      rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
      exact h₁.trans (mul_le_mul_right h₂ _)
    _ ≤ liminf (fun k => ∫⁻ z : ℝ, ENNReal.ofReal C * v k z) atTop :=
      lintegral_liminf_le fun k => (hv k).const_mul _
    _ = ENNReal.ofReal C * liminf (fun k => ∫⁻ x, q k x ∂μ) atTop := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hqv,
        ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ f x‖ ∂μ := by
      apply mul_le_mul_right
      refine le_trans (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)) ?_
      refine (limsup_lintegral_le (fun _ => (L : ℝ≥0∞)) hq ?_ (by simp)).trans
        (lintegral_mono_ae hqd)
      intro k
      exact ae_of_all _ fun x => by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (lowerEnvelope_diff_le hf (he k) x)


private theorem uniform_probability {n : ℕ} {K : Set (Space n)}
    (h0 : volume K ≠ 0) (hvolfin : volume K ≠ ⊤) : IsProbabilityMeasure (uniform K) := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 hvolfin]

private theorem uniform_ac {n : ℕ} (K : Set (Space n)) :
    uniform K ≪ (volume : Measure (Space n)) := by
  unfold uniform
  exact Measure.AbsolutelyContinuous.mk fun s _ hs => by
    rw [Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply (by assumption), measure_mono_null inter_subset_left hs, mul_zero]

private theorem uniform_mem {n : ℕ} {K : Set (Space n)} (hK : MeasurableSet K) :
    ∀ᵐ x ∂uniform K, x ∈ K := by
  apply ae_iff.mpr
  change uniform K Kᶜ = 0
  rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hK.compl]
  simp

private theorem uniform_memLp {n : ℕ} {K : Set (Space n)} (hK : MeasurableSet K)
    (hbd : Bornology.IsBounded K) [IsProbabilityMeasure (uniform K)] :
    MemLp id 2 (uniform K) := by
  obtain ⟨R, hR⟩ := hbd.isCompact_closure.exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  refine MemLp.of_bound continuous_id.aestronglyMeasurable R ?_
  filter_upwards [uniform_mem hK] with x hx
  exact hR x (subset_closure hx)

private theorem uniform_support_full {n : ℕ} {K : Set (Space n)} (hK : MeasurableSet K) (hconv : Convex ℝ K)
    (hvol : volume K ≠ ⊤) (hne : (interior K).Nonempty) [hμ : IsProbabilityMeasure (uniform K)] :
    FunctionalInequalities.Probability.affineSupport (⟨uniform K, hμ⟩ : ProbabilityMeasure (Space n)) = ⊤ := by
  have hsub : interior K ⊆ (uniform K).support := by
    intro x hx
    apply (Measure.mem_support_iff_forall x).mpr
    intro U hU
    obtain ⟨e, he, heU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (isOpen_interior.mem_nhds hx))
    have hvolB := Metric.isOpen_ball.measure_pos (volume : Measure (Space n))
      (Metric.nonempty_ball.mpr he : (Metric.ball x e).Nonempty)
    refine lt_of_lt_of_le ?_ (measure_mono fun y hy => (heU hy).1)
    rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hK,
      inter_eq_left.mpr (fun y hy => interior_subset (heU hy).2)]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hvol) hvolB.ne'
  unfold FunctionalInequalities.Probability.affineSupport
  have hspan : affineSpan ℝ (interior K) = ⊤ :=
    hconv.interior.interior_nonempty_iff_affineSpan_eq_top.mp (by simpa using hne)
  rw [← top_le_iff, ← hspan]
  exact affineSpan_mono ℝ hsub

private theorem volume_logconvex_combo {d : ℕ} (A B : Set (Space (d + 1)))
    (hA : IsCompact A) (hB : IsCompact B) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    volume A ^ t * volume B ^ (1 - t) ≤ volume (t • A + (1 - t) • B) := by
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · simp [ENNReal.zero_rpow_of_pos ht]
  rcases B.eq_empty_or_nonempty with rfl | hBn
  · simp [ENNReal.zero_rpow_of_pos (sub_pos.mpr ht1)]
  have h1 : 0 < 1 - t := sub_pos.mpr ht1
  have hS := (hA.smul t).add (hB.smul (1 - t))
  have hBM := brunn_minkowski_euclideanSpace (hAn.smul_set (a := t))
    (hA.smul t).isClosed.measurableSet (hBn.smul_set (a := 1 - t))
    (hB.smul (1 - t)).isClosed.measurableSet hS.isClosed.measurableSet
  rw [Measure.addHaar_smul, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity : 0 ≤ t ^ (d + 1)),
    abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ (d + 1))] at hBM
  let a := (volume A).toReal
  let b := (volume B).toReal
  let s := (volume (t • A + (1 - t) • B)).toReal
  have ea : volume A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA.measure_lt_top.ne).symm
  have eb : volume B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hB.measure_lt_top.ne).symm
  have es : volume (t • A + (1 - t) • B) = ENNReal.ofReal s :=
    (ENNReal.ofReal_toReal hS.measure_lt_top.ne).symm
  let p : ℝ := ((d : ℝ) + 1)⁻¹
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p = ((d + 1 : ℕ) : ℝ)⁻¹ := by simp [p]
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  change (ENNReal.ofReal (t ^ (d + 1)) * volume A) ^ p +
    (ENNReal.ofReal ((1 - t) ^ (d + 1)) * volume B) ^ p ≤
    volume (t • A + (1 - t) • B) ^ p at hBM
  rw [ea, eb, es, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) ha) hp,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) hb) hp,
    ENNReal.ofReal_rpow_of_nonneg hs hp, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hBM
  rw [Real.mul_rpow (by positivity) ha, Real.mul_rpow (by positivity) hb, hp',
    Real.pow_rpow_inv_natCast ht.le (by omega), Real.pow_rpow_inv_natCast h1.le (by omega),
    ← hp'] at hBM
  have hgeom := Real.geom_mean_le_arith_mean2_weighted ht.le h1.le
    (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p) (by ring)
  have h := pow_le_pow_left₀ (by positivity) (hgeom.trans hBM) (d + 1)
  rw [mul_pow, ← Real.rpow_mul ha, ← Real.rpow_mul hb, ← Real.rpow_mul_natCast ha,
    ← Real.rpow_mul_natCast hb, hp', Real.rpow_inv_natCast_pow hs (by omega)] at h
  have e₁ : ((d + 1 : ℕ) : ℝ)⁻¹ * t * ((d + 1 : ℕ) : ℝ) = t := by field_simp
  have e₂ : ((d + 1 : ℕ) : ℝ)⁻¹ * (1 - t) * ((d + 1 : ℕ) : ℝ) = 1 - t := by field_simp
  rw [e₁, e₂] at h
  rw [ea, eb, es, ENNReal.ofReal_rpow_of_nonneg ha ht.le,
    ENNReal.ofReal_rpow_of_nonneg hb h1.le, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

private theorem uniform_logConcave_compact {d : ℕ} {K : Set (Space (d + 1))} (hK : IsCompact K)
    (hconv : Convex ℝ K) (h0 : volume K ≠ 0) [hμ : IsProbabilityMeasure (uniform K)] :
    FunctionalInequalities.KLS.LogConcave (⟨uniform K, hμ⟩ : ProbabilityMeasure (Space (d + 1))) := by
  intro A B hA hB t ht ht1
  let S := {z | ∃ x ∈ A, ∃ y ∈ B, z = t • x + (1 - t) • y}
  change uniform K A ^ t * uniform K B ^ (1 - t) ≤ uniform K S
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  simp only [uniform, Measure.smul_apply, Measure.restrict_apply' hK.isClosed.measurableSet, smul_eq_mul,
    ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.mul_rpow_of_nonneg _ _ h1]
  have hsub : t • (A ∩ K) + (1 - t) • (B ∩ K) ⊆ S ∩ K := by
    rintro _ ⟨_, ⟨x, ⟨hxA, hxK⟩, rfl⟩, _, ⟨y, ⟨hyB, hyK⟩, rfl⟩, rfl⟩
    exact ⟨⟨x, hxA, y, hyB, rfl⟩, hconv hxK hyK ht.le h1 (by ring)⟩
  calc
    _ = ((volume K)⁻¹ ^ t * (volume K)⁻¹ ^ (1 - t)) *
          (volume (A ∩ K) ^ t * volume (B ∩ K) ^ (1 - t)) := by ring
    _ = (volume K)⁻¹ * (volume (A ∩ K) ^ t * volume (B ∩ K) ^ (1 - t)) := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr hK.measure_lt_top.ne)
        (ENNReal.inv_ne_top.mpr h0), add_sub_cancel, ENNReal.rpow_one]
    _ ≤ _ := mul_le_mul_right
      ((volume_logconvex_combo _ _ (hA.inter_right hK.isClosed) (hB.inter_right hK.isClosed) ht ht1).trans
        (measure_mono hsub)) _

private theorem uniform_logConcave {n : ℕ} (hn : 0 < n) {K : Set (Space n)}
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K)
    (h0 : volume K ≠ 0) [hμ : IsProbabilityMeasure (uniform K)] :
    FunctionalInequalities.KLS.LogConcave (⟨uniform K, hμ⟩ : ProbabilityMeasure (Space n)) := by
  have hre : (volume : Measure (Space n)).restrict K = volume.restrict (closure K) := by
    apply Measure.restrict_congr_set
    have hfr : ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ frontier K :=
      ae_iff.mpr (by simpa using hconv.addHaar_frontier volume)
    filter_upwards [hfr] with x hx
    exact propext ⟨fun h => subset_closure h, fun h => interior_subset (by
      by_contra h'; exact hx ⟨h, h'⟩)⟩
  have hvol : volume K = volume (closure K) := by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun m : Measure (Space n) => m univ) hre
  have hu : uniform K = uniform (closure K) := by simp only [uniform, hre, hvol]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hcl0 : volume (closure K) ≠ 0 := by
    rw [← hvol]
    exact h0
  have hcl : IsCompact (closure K) := hbdd.isCompact_closure
  have hprob : IsProbabilityMeasure (uniform (closure K)) := uniform_probability hcl0 hcl.measure_ne_top
  let ν : ProbabilityMeasure (Space (d + 1)) := ⟨uniform (closure K), hprob⟩
  have heq : (⟨uniform K, hμ⟩ : ProbabilityMeasure (Space (d + 1))) = ν := Subtype.ext hu
  have hlog : FunctionalInequalities.KLS.LogConcave ν :=
    uniform_logConcave_compact (d := d) hcl hconv.closure hcl0
  exact heq.symm ▸ hlog


private theorem logConcave_map_affine {n : ℕ} {μ : ProbabilityMeasure (Space n)}
    (hμ : FunctionalInequalities.KLS.LogConcave μ) (W : Space n ≃L[ℝ] Space n) (m : Space n) :
    FunctionalInequalities.KLS.LogConcave
      (FunctionalInequalities.Probability.mapContinuousLinearEquiv
        (FunctionalInequalities.Probability.translateLaw μ (-m)) W) := by
  let e : Space n ≃ₜ Space n := (Homeomorph.addLeft (-m)).trans W.toHomeomorph
  let ν := FunctionalInequalities.Probability.mapContinuousLinearEquiv
      (FunctionalInequalities.Probability.translateLaw μ (-m)) W
  have hmap : (ν : Measure (Space n)) = (μ : Measure (Space n)).map e := by
    simp only [ν, FunctionalInequalities.Probability.coe_mapContinuousLinearEquiv,
      FunctionalInequalities.Probability.coe_translateLaw]
    rw [Measure.map_map W.continuous.measurable (by fun_prop)]
    rfl
  intro A B hA hB t ht ht1
  change (ν : Measure (Space n)) A ^ t * (ν : Measure (Space n)) B ^ (1 - t) ≤
    (ν : Measure (Space n)) {z | ∃ x ∈ A, ∃ y ∈ B, z = t • x + (1 - t) • y}
  have hC : {z | ∃ x ∈ A, ∃ y ∈ B, z = t • x + (1 - t) • y} = t • A + (1 - t) • B := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  rw [hmap, hC, Measure.map_apply e.continuous.measurable hA.isClosed.measurableSet,
    Measure.map_apply e.continuous.measurable hB.isClosed.measurableSet,
    Measure.map_apply e.continuous.measurable ((hA.smul t).add (hB.smul (1 - t))).isClosed.measurableSet]
  refine (hμ (e ⁻¹' A) (e ⁻¹' B) (e.isCompact_preimage.mpr hA) (e.isCompact_preimage.mpr hB) t ht ht1).trans
    (measure_mono ?_)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change e (t • x + (1 - t) • y) ∈ t • A + (1 - t) • B
  have he (r : Space n) : e r = W (-m + r) := rfl
  have eq : e (t • x + (1 - t) • y) = t • e x + (1 - t) • e y := by
    simp only [he, ← map_smul, ← map_add]
    congr 1
    simp only [smul_add, sub_smul, one_smul]
    abel
  rw [eq]
  exact ⟨_, ⟨e x, hx, rfl⟩, _, ⟨e y, hy, rfl⟩, rfl⟩

private theorem absContinuous_affine {n : ℕ} {μ : ProbabilityMeasure (Space n)}
    (hac : (μ : Measure (Space n)) ≪ volume) (W : Space n ≃L[ℝ] Space n) (m : Space n) :
    (FunctionalInequalities.Probability.mapContinuousLinearEquiv
        (FunctionalInequalities.Probability.translateLaw μ (-m)) W : Measure (Space n)) ≪ volume := by
  have ht : Measure.QuasiMeasurePreserving (fun x => -m + x) (volume : Measure (Space n)) volume :=
    quasiMeasurePreserving_add_left volume (-m)
  have hW : Measure.QuasiMeasurePreserving W (volume : Measure (Space n)) volume := by
    let A : Space n →ₗ[ℝ] Space n := W.toLinearEquiv.toLinearMap
    have hdet : LinearMap.det A ≠ 0 := by
      exact LinearEquiv.isUnit_det' W.toLinearEquiv |>.ne_zero
    have heq : (volume : Measure (Space n)).map W = ENNReal.ofReal |(LinearMap.det A)⁻¹| • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
    refine ⟨W.continuous.measurable, ?_⟩
    rw [heq]
    exact Measure.AbsolutelyContinuous.mk fun s _ hs => by rw [Measure.smul_apply, hs, smul_zero]
  rw [FunctionalInequalities.Probability.coe_mapContinuousLinearEquiv,
    FunctionalInequalities.Probability.coe_translateLaw]
  exact ((hac.map ht.measurable).trans ht.absolutelyContinuous |>.map hW.measurable).trans
    hW.absolutelyContinuous

private theorem whiten_uniform {n : ℕ} {K : Set (Space n)} (hK : MeasurableSet K)
    (hbd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty)
    (hvol : volume K ≠ ⊤) [hμ : IsProbabilityMeasure (uniform K)] :
    ∃ W : Space n ≃L[ℝ] Space n,
      let μ : ProbabilityMeasure (Space n) := ⟨uniform K, hμ⟩
      let m := ∫ x, x ∂uniform K
      let ν := FunctionalInequalities.Probability.mapContinuousLinearEquiv
        (FunctionalInequalities.Probability.translateLaw μ (-m)) W
      FunctionalInequalities.KLS.Isotropic ν ∧
        ‖(W.symm : Space n →L[ℝ] Space n)‖ ^ 2 = ‖FunctionalInequalities.Covariance.operator (uniform K)‖ := by
  let μ : ProbabilityMeasure (Space n) := ⟨uniform K, hμ⟩
  let m := ∫ x, x ∂uniform K
  let T := FunctionalInequalities.Covariance.operator (uniform K)
  have hmem := uniform_memLp hK hbd
  have hfull := uniform_support_full hK hconv hvol hne
  have hsym : T.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫ = ⟪x, T y⟫
    rw [← real_inner_comm x (T y)]
    exact (FunctionalInequalities.Covariance.operator_inner _ _ _).trans
      ((covarianceBilin_comm (μ := uniform K) x y).trans (FunctionalInequalities.Covariance.operator_inner _ _ _).symm)
  obtain ⟨W, hWadj, hW⟩ := FunctionalInequalities.exists_whitening_of_isSymmetric_readable T hsym
    (fun v hv => FunctionalInequalities.Covariance.inner_operator_self_pos_of_affineSupport_eq_top_readable
      μ hmem hfull hv)
  let μ₀ := FunctionalInequalities.Probability.translateLaw μ (-m)
  let ν := FunctionalInequalities.Probability.mapContinuousLinearEquiv μ₀ W
  let R : Space n →L[ℝ] Space n := W.symm
  have hR : T = R.adjoint.comp R := by
    ext x : 1
    apply ext_inner_right ℝ
    intro y
    change ⟪T x, y⟫ = ⟪R.adjoint (R x), y⟫
    rw [R.adjoint_inner_left]
    simpa [R] using hW (W.symm x) (W.symm y)
  have hmp₀ := FunctionalInequalities.Probability.measurePreserving_translate μ (-m)
  have hmp := FunctionalInequalities.Probability.measurePreserving_mapContinuousLinearEquiv μ₀ W
  have hm₀ : MemLp id 2 (μ₀ : Measure (Space n)) := by
    rw [FunctionalInequalities.Probability.coe_translateLaw]
    apply (measurableEmbedding_addLeft (-m)).memLp_map_measure_iff.mpr
    exact (memLp_const (-m)).add hmem
  have hm₁ : MemLp id 2 (ν : Measure (Space n)) := by
    rw [FunctionalInequalities.Probability.coe_mapContinuousLinearEquiv]
    exact (W.toHomeomorph.toMeasurableEquiv.measurableEmbedding.memLp_map_measure_iff).mpr
      ((W : Space n →L[ℝ] Space n).comp_memLp' hm₀)
  refine ⟨W, ⟨⟨hm₁, ?_, ?_⟩, ?_⟩⟩
  · have hmean : ∫ x, x ∂(μ₀ : Measure (Space n)) = 0 := by
      have ht : (∫ x, -m + x ∂uniform K) = ∫ x, x ∂(μ₀ : Measure (Space n)) :=
        hmp₀.integral_comp (measurableEmbedding_addLeft (-m)) id
      rw [← ht]
      change (∫ x, -m + x ∂uniform K) = 0
      have hi : Integrable (fun x : Space n => x) (uniform K) := hmem.integrable (by norm_num)
      rw [integral_add (integrable_const (-m)) hi, integral_const,
        probReal_univ, one_smul]
      change -m + m = 0
      simp
    change (∫ x, x ∂(ν : Measure (Space n))) = 0
    have ht : (∫ x, W x ∂(μ₀ : Measure (Space n))) = ∫ x, x ∂(ν : Measure (Space n)) :=
      hmp.integral_comp W.toHomeomorph.toMeasurableEquiv.measurableEmbedding id
    rw [← ht]
    change (∫ x, W x ∂(μ₀ : Measure (Space n))) = 0
    rw [W.integral_comp_comm, hmean, map_zero]
  · change FunctionalInequalities.Covariance.operator (ν : Measure (Space n)) = _
    rw [FunctionalInequalities.Probability.coe_mapContinuousLinearEquiv,
      FunctionalInequalities.Covariance.operator_map_continuousLinearEquiv_readable, hWadj]
    have heq : FunctionalInequalities.Covariance.operator (μ₀ : Measure (Space n)) = T := by
      change InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin (μ₀ : Measure (Space n))) = _
      rw [FunctionalInequalities.Probability.coe_translateLaw, covarianceBilin_map_const_add]
      rfl
    rw [heq]
    ext x : 1
    apply ext_inner_right ℝ
    intro y
    change ⟪W (T (W x)), y⟫ = ⟪x, y⟫
    calc
      _ = ⟪T (W x), (W : Space n →L[ℝ] Space n).adjoint y⟫ :=
        ((W : Space n →L[ℝ] Space n).adjoint_inner_right _ _).symm
      _ = _ := by rw [hWadj]; exact hW x y
  · change ‖R‖ ^ 2 = ‖T‖
    rw [hR, ContinuousLinearMap.norm_adjoint_comp_self, pow_two]


private theorem uniform_L1 {n : ℕ} (hn : 0 < n) {K : Set (Space n)} (hK : IsOpen K)
    (hbd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {C : ℝ} (hC : 0 < C)
    (hCheeger : ∀ (n : ℕ) (μ : ProbabilityMeasure (Space n)),
      FunctionalInequalities.KLS.LogConcave μ → FunctionalInequalities.KLS.Isotropic μ →
      SongZhangKLS.cheegerPsi (μ : Measure (Space n)) ≤ ENNReal.ofReal C)
    (f : Space n → ℝ) (hf : LocallyLipschitz f) :
    ∃ m : ℝ, (∫⁻ x in K, ENNReal.ofReal |f x - m|) ≤
      (ENNReal.ofReal C * covarianceNorm K ^ (1 / 2 : ℝ)) *
        ∫⁻ x in K, ENNReal.ofReal ‖fderiv ℝ f x‖ := by
  classical
  have h0 := (hK.measure_pos (volume : Measure (Space n)) hne).ne'
  have hvolfin := hbd.measure_lt_top (μ := (volume : Measure (Space n))).ne
  have hprob := uniform_probability h0 hvolfin
  let μ : ProbabilityMeasure (Space n) := ⟨uniform K, hprob⟩
  let b : Space n := ∫ x, x ∂uniform K
  obtain ⟨W, hiso, hWnorm⟩ := whiten_uniform hK.measurableSet hbd hconv
    (by simpa [hK.interior_eq] using hne) hvolfin
  let μ₀ := FunctionalInequalities.Probability.translateLaw μ (-b)
  let ν := FunctionalInequalities.Probability.mapContinuousLinearEquiv μ₀ W
  let T : Space n → Space n := fun x => W.symm x + b
  have hmp₀ : MeasurePreserving (fun x : Space n => x + b) (μ₀ : Measure (Space n)) (uniform K) := by
    simpa [μ₀, μ, add_comm] using FunctionalInequalities.Probability.measurePreserving_translate_symm μ (-b)
  have hmp : MeasurePreserving T (ν : Measure (Space n)) (uniform K) :=
    hmp₀.comp (FunctionalInequalities.Probability.measurePreserving_mapContinuousLinearEquiv_symm μ₀ W)
  have hlog := logConcave_map_affine (uniform_logConcave hn hbd hconv h0) W b
  have hac : (ν : Measure (Space n)) ≪ volume := absContinuous_affine (μ := μ) (uniform_ac K) W b
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hbd.isCompact_closure hf.locallyLipschitzOn
  obtain ⟨g, hg, heq⟩ := hL.extend_real
  let F : Space n → ℝ := g ∘ T
  let R : Space n →L[ℝ] Space n := W.symm
  have hT : LipschitzWith ‖R‖₊ T := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (R x + b) (R y + b) ≤ _
    rw [dist_add_right]
    exact R.lipschitz.dist_le_mul _ _
  have hF : LipschitzWith (L * ‖R‖₊) F := hg.comp hT
  obtain ⟨B, hB⟩ := hbd.isCompact_closure.exists_bound_of_continuousOn
    (f := g) hg.continuous.continuousOn
  have hB' : ∀ᵐ x ∂(ν : Measure (Space n)), |F x| ≤ B := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (uniform_mem hK.measurableSet)] with x hx
    simpa [F, Real.norm_eq_abs] using hB (T x) (subset_closure hx)
  obtain ⟨m, hm⟩ := cheeger_lipschitz hac hC (hCheeger n ν hlog hiso) hF B hB'
  have hdev : (∫⁻ x, ENNReal.ofReal |F x - m| ∂(ν : Measure (Space n))) =
      ∫⁻ x, ENNReal.ofReal |f x - m| ∂uniform K := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal |g x - m| ∂uniform K := by
        have hgMeas : Measurable (fun x => ENNReal.ofReal |g x - m|) :=
          (hg.continuous.sub continuous_const).abs.measurable.ennreal_ofReal
        exact hmp.lintegral_comp hgMeas
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [uniform_mem hK.measurableSet] with x hx
        rw [← heq (subset_closure hx)]
  have hderiv : ∀ᵐ x ∂(ν : Measure (Space n)), ENNReal.ofReal ‖fderiv ℝ F x‖ ≤
      ENNReal.ofReal ‖R‖ * ENNReal.ofReal ‖fderiv ℝ f (T x)‖ := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (uniform_mem hK.measurableSet),
      hmp.quasiMeasurePreserving.ae ((uniform_ac K).ae_le (ae_differentiable hf))] with x hx hdiff
    have hEq : g =ᶠ[𝓝 (T x)] f := by
      filter_upwards [hK.mem_nhds hx] with y hy
      exact (heq (subset_closure hy)).symm
    have hg' := hdiff.hasFDerivAt.congr_of_eventuallyEq hEq
    have hT' : HasFDerivAt T R x := R.hasFDerivAt.add_const b
    have hF' : HasFDerivAt F ((fderiv ℝ f (T x)).comp R) x := hg'.comp x hT'
    rw [hF'.fderiv, ← ENNReal.ofReal_mul (norm_nonneg R)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hscale : ENNReal.ofReal ‖R‖ = covarianceNorm K ^ (1 / 2 : ℝ) := by
    unfold covarianceNorm
    rw [← hWnorm, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]
  have h := hm.trans (mul_le_mul_right (lintegral_mono_ae hderiv) (ENNReal.ofReal C))
  rw [hdev, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have hgMeas : Measurable (fun x => ENNReal.ofReal ‖fderiv ℝ f x‖) :=
    (measurable_fderiv ℝ f).norm.ennreal_ofReal
  rw [hmp.lintegral_comp hgMeas, hscale, ← mul_assoc] at h
  have hdiv : (volume K)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hvolfin
  have hdiv' : (volume K)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h0
  refine ⟨m, ?_⟩
  simp only [uniform, lintegral_smul_measure, smul_eq_mul] at h
  rw [mul_left_comm (ENNReal.ofReal C * covarianceNorm K ^ (1 / 2 : ℝ))] at h
  exact (ENNReal.mul_le_mul_iff_right hdiv hdiv').mp h


private theorem covariance_le_poincare {n : ℕ} {K : Set (Space n)} (hK : IsOpen K)
    (hbd : Bornology.IsBounded K) (hne : K.Nonempty) : covarianceNorm K ≤ poincare K := by
  classical
  by_cases htop : poincare K = ⊤
  · rw [htop]; exact le_top
  set P := (poincare K).toReal with hPdef
  have hP : poincare K = ENNReal.ofReal P := (ENNReal.ofReal_toReal htop).symm
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have h0 := (hK.measure_pos (volume : Measure (Space n)) hne).ne'
  have hvolfin := hbd.measure_lt_top (μ := (volume : Measure (Space n))).ne
  have := uniform_probability h0 hvolfin
  have hmem := uniform_memLp hK.measurableSet hbd
  set V : ℝ := (volume K).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos h0 hvolfin
  have hv : volume K = ENNReal.ofReal V := (ENNReal.ofReal_toReal hvolfin).symm
  let T := FunctionalInequalities.Covariance.operator (uniform K)
  have hsym : T.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫ = ⟪x, T y⟫
    rw [← real_inner_comm x (T y)]
    exact (FunctionalInequalities.Covariance.operator_inner _ _ _).trans
      ((covarianceBilin_comm (μ := uniform K) x y).trans (FunctionalInequalities.Covariance.operator_inner _ _ _).symm)
  suffices hnorm : ‖T‖ ≤ P by
    rw [hP]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hpos (v : Space n) : 0 ≤ ⟪T v, v⟫ := by
    change 0 ≤ ⟪FunctionalInequalities.Covariance.operator (uniform K) v, v⟫
    rw [FunctionalInequalities.Covariance.operator_inner]
    exact covarianceBilin_self_nonneg v
  rw [T.norm_eq_iSup_rayleighQuotient hsym]
  apply ciSup_le
  intro v
  change |inner ℝ (T v) v / ‖v‖ ^ 2| ≤ P
  rw [abs_of_nonneg (div_nonneg (hpos v) (sq_nonneg _))]
  by_cases hvv : v = 0
  · simp [hvv, hP0]
  have hn2 : 0 < ‖v‖ ^ 2 := by positivity
  rw [div_le_iff₀ hn2]
  let g : Space n → ℝ := innerSL ℝ v
  have hg : ContDiff ℝ 1 g := (innerSL ℝ v).contDiff
  obtain ⟨u, hu, hgrad⟩ := KV.smooth_mem_H1 hK hbd g hg
  have hpartial (i : Fin n) (x : Space n) : HunterPDE.Shared.partialDeriv g i x = v i := by
    unfold HunterPDE.Shared.partialDeriv g
    rw [ContinuousLinearMap.fderiv]
    simp [EuclideanSpace.inner_single_right]
  have hnorm_grad (i : Fin n) : ‖u.grad i‖ ^ 2 = V * (v i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : (∫ x in K, inner ℝ ((u.grad i : Space n → ℝ) x) ((u.grad i : Space n → ℝ) x)) =
        ∫ _x in K, (v i) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hgrad i] with x hx
      simp [hx, hpartial, Real.norm_eq_abs]
    rw [heq, setIntegral_const, smul_eq_mul, Measure.real, ← hV]
  have hE : scalarEnergy u = ENNReal.ofReal (V * ‖v‖ ^ 2) := by
    unfold scalarEnergy
    simp only [hnorm_grad]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum,
      EuclideanSpace.real_norm_sq_eq]
  let m := ∫ x, g x ∂uniform K
  have hm : m = V⁻¹ * ∫ x in K, g x := by
    simp [m, V, uniform, integral_smul_measure, ENNReal.toReal_inv]
  have hvar : variance u.val = ∫⁻ z in K, ENNReal.ofReal ((g z - m) ^ 2) := by
    unfold variance
    simp only
    rw [integral_congr_ae hu, hm]
    apply lintegral_congr_ae
    filter_upwards [hu] with x hx
    change (u.val : Space n → ℝ) x = g x at hx
    change ENNReal.ofReal (((u.val : Space n → ℝ) x - (volume K).toReal⁻¹ * ∫ y in K, g y) ^ 2) =
      ENNReal.ofReal ((g x - V⁻¹ * ∫ y in K, g y) ^ 2)
    rw [hx, hV]
  have hlinearVar : ENNReal.ofReal (inner ℝ (T v) v) = (volume K)⁻¹ * variance u.val := by
    rw [hvar]
    have hvarCov : inner ℝ (T v) v = Var[g; uniform K] := by
      rw [show inner ℝ (T v) v = covarianceBilin (uniform K) v v from
        FunctionalInequalities.Covariance.operator_inner _ _ _, covarianceBilin_self hmem]
      rfl
    rw [hvarCov, ProbabilityTheory.variance, ENNReal.ofReal_toReal]
    · unfold evariance
      simp only [uniform, lintegral_smul_measure, smul_eq_mul, m, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · apply evariance_ne_top
      exact (innerSL ℝ v).comp_memLp' hmem
  have hvarbound : variance u.val ≤ ENNReal.ofReal P * scalarEnergy u := by
    unfold poincare at hP
    have hneC : Nonempty {C : ℝ≥0∞ | ∀ g : H1 K, variance g.val ≤ C * scalarEnergy g} := by
      by_contra h
      have hempty : {C : ℝ≥0∞ | ∀ g : H1 K, variance g.val ≤ C * scalarEnergy g} = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (fun ⟨p, hp⟩ => h ⟨⟨p, hp⟩⟩)
      rw [hempty, sInf_empty] at hP
      exact ENNReal.ofReal_ne_top hP.symm
    have hEnergy : scalarEnergy u ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
    rw [← hP, sInf_eq_iInf', ENNReal.iInf_mul'
      (fun h _ => (hEnergy h).elim) (fun _ => hneC)]
    exact le_iInf fun C => C.2 u
  have hbound := mul_le_mul_right hvarbound (volume K)⁻¹
  rw [← hlinearVar, hE, ENNReal.ofReal_mul hV0.le, ← hv] at hbound
  have eh : (volume K)⁻¹ * (ENNReal.ofReal P * (volume K * ENNReal.ofReal (‖v‖ ^ 2))) =
      ENNReal.ofReal (P * ‖v‖ ^ 2) := by
    rw [ENNReal.ofReal_mul hP0, mul_left_comm (volume K)⁻¹, ← mul_assoc (volume K)⁻¹,
      ENNReal.inv_mul_cancel h0 hvolfin, one_mul]
  rw [eh] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP0 (sq_nonneg _))).mp hbound


private theorem apply_radial_fderiv {n : ℕ} {K : Set (Space n)} (c : Space n)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {f : Space n → ℝ} (hf : LocallyLipschitz f) :
    LocallyLipschitz (f ∘ radial c a) ∧
      ∀ᵐ x ∂volume.restrict K, ‖fderiv ℝ (f ∘ radial c a) x‖ ≤ ‖fderiv ℝ f (radial c a x)‖ := by
  let R : Space n →L[ℝ] Space n := a • ContinuousLinearMap.id ℝ (Space n)
  have hR (x : Space n) : radial c a x = R x + (c - a • c) := by
    simp only [radial, R, smul_apply, ContinuousLinearMap.id_apply, smul_sub]
    abel
  have hlip : LipschitzWith ‖R‖₊ (radial c a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hR, hR, dist_add_right]
    exact R.lipschitz.dist_le_mul _ _
  refine ⟨hf.comp hlip.locallyLipschitz, ?_⟩
  apply ae_restrict_of_ae
  filter_upwards [(radial_quasiMeasurePreserving c ha.ne').ae (ae_differentiable hf)] with x hx
  have h : HasFDerivAt (radial c a) R x := by
    have heq : radial c a = fun y => R y + (c - a • c) := funext hR
    rw [heq]
    exact R.hasFDerivAt.add_const (c - a • c)
  rw [(hx.hasFDerivAt.comp x h).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hr : ‖R‖ ≤ 1 := by
    rw [show R = a • ContinuousLinearMap.id ℝ (Space n) from rfl, norm_smul,
      Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Space n)) ha.le).trans
      (by simpa using ha1)
  simpa using mul_le_mul_of_nonneg_left hr (norm_nonneg (fderiv ℝ f (radial c a x)))

private theorem weighted_L1_open {n : ℕ} (hn : 0 < n) {K : Set (Space n)} (hK : IsOpen K)
    (hbd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r : ℝ} (hr : 0 < r)
    (hB : Metric.ball c r ⊆ K) {C : ℝ} (hC : 0 < C)
    (hCheeger : ∀ (n : ℕ) (μ : ProbabilityMeasure (Space n)),
      FunctionalInequalities.KLS.LogConcave μ → FunctionalInequalities.KLS.Isotropic μ →
      SongZhangKLS.cheegerPsi (μ : Measure (Space n)) ≤ ENNReal.ofReal C)
    (f : Space n → ℝ) (hf : LocallyLipschitz f) :
    ∃ z : ℝ, (∫⁻ x in K, ENNReal.ofReal |f x - z|) ≤
      ENNReal.ofReal (64 + 4 * C) * (n : ENNReal) * (poincare K) ^ (1 / 2 : ℝ) /
        ENNReal.ofReal r *
        ∫⁻ x in K, ENNReal.ofReal (boundaryDistance K x * ‖fderiv ℝ f x‖) := by
  have hc : c ∈ K := hB (Metric.mem_ball_self hr)
  have hne : K.Nonempty := ⟨c, hc⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfr : (frontier K).Nonempty := nonempty_frontier_iff.mpr
    ⟨hne, fun h => NormedSpace.unbounded_univ ℝ (Space n) (h ▸ hbd)⟩
  obtain ⟨a, ha, ha1, haPow, haEq⟩ := exists_radial_parameter hn
  let M := ‖FunctionalInequalities.Covariance.operator (uniform K)‖
  let D := 32 * (n : ℝ) * Real.sqrt M
  have hD (x : Space n) (hx : x ∈ K) : ‖x - c‖ ≤ D := by
    have hw := (KV.width_bound (Nat.succ_le_of_lt hn) hK hbd hconv hx hc).2
    have he : 1024 * (n : ENNReal) ^ (2 : ℕ) * covarianceNorm K =
        ENNReal.ofReal (1024 * (n : ℝ) ^ 2 * M) := by
      unfold covarianceNorm
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      norm_num [M]
    rw [he] at hw
    have hw' := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 1024 * (n : ℝ) ^ 2 * M by positivity)).mp hw
    have hDsq : D ^ 2 = 1024 * (n : ℝ) ^ 2 * M := by
      dsimp only [D]
      rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _)]
      ring
    rw [← hDsq] at hw'
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hw'
  have hρ := radial_weighted hK.measurableSet hconv hfr hr hB hD ha ha1.le haPow hf
  obtain ⟨hF, hder⟩ := apply_radial_fderiv (K := K) c ha ha1.le hf
  obtain ⟨z, hz⟩ := uniform_L1 hn hK hbd hconv hne hC hCheeger _ hF
  have hncv : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
  have hroot : covarianceNorm K ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt M) := by
    rw [Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
  let I : ℝ≥0∞ := ∫⁻ x in K, ENNReal.ofReal (boundaryDistance K x * ‖fderiv ℝ f x‖)
  have hA : (∫⁻ x in K, ENNReal.ofReal |f x - f (radial c a x)|) ≤
      (ENNReal.ofReal 64 * (n : ENNReal) * covarianceNorm K ^ (1 / 2 : ℝ) /
        ENNReal.ofReal r) * I := by
    have he : ENNReal.ofReal (2 * D / r) = ENNReal.ofReal 64 * (n : ENNReal) *
        covarianceNorm K ^ (1 / 2 : ℝ) / ENNReal.ofReal r := by
      rw [hroot, hncv, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_div_of_pos hr]
      congr 1
      dsimp [D]
      ring
    exact he ▸ hρ
  have hB' : (∫⁻ x in K, ENNReal.ofReal |f (radial c a x) - z|) ≤
      (ENNReal.ofReal (4 * C) * (n : ENNReal) * covarianceNorm K ^ (1 / 2 : ℝ) /
        ENNReal.ofReal r) * I := by
    have hc' := radial_core hK.measurableSet hconv hfr hr hB ha ha1.le haPow haEq hn f
    refine hz.trans ((mul_le_mul_right (lintegral_mono_ae (hder.mono fun _ hx =>
      ENNReal.ofReal_le_ofReal hx)) _).trans ?_)
    refine (mul_le_mul_right hc' _).trans_eq ?_
    rw [← mul_assoc, hroot, hncv, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hr]
    congr 2
    ring
  have hsum (x : Space n) : ENNReal.ofReal |f x - z| ≤
      ENNReal.ofReal |f x - f (radial c a x)| + ENNReal.ofReal |f (radial c a x) - z| := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    exact abs_sub_le _ _ _
  have hfirst : Measurable (fun x => ENNReal.ofReal |f x - f (radial c a x)|) := by
    have hf' := hf.continuous
    have hrad : Continuous (radial c a) := by unfold radial; fun_prop
    fun_prop
  refine ⟨z, ?_⟩
  calc
    _ ≤ ∫⁻ x in K, ENNReal.ofReal |f x - f (radial c a x)| +
        ENNReal.ofReal |f (radial c a x) - z| := lintegral_mono hsum
    _ ≤ (ENNReal.ofReal 64 * (n : ENNReal) * covarianceNorm K ^ (1 / 2 : ℝ) / ENNReal.ofReal r) * I +
        (ENNReal.ofReal (4 * C) * (n : ENNReal) * covarianceNorm K ^ (1 / 2 : ℝ) / ENNReal.ofReal r) * I := by
      rw [lintegral_add_left hfirst]
      exact add_le_add hA hB'
    _ = (ENNReal.ofReal (64 + 4 * C) * (n : ENNReal) * covarianceNorm K ^ (1 / 2 : ℝ) /
        ENNReal.ofReal r) * I := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), add_mul, add_mul]
      simp only [div_eq_mul_inv, add_mul]
    _ ≤ _ := by
      have hpow := ENNReal.rpow_le_rpow (covariance_le_poincare hK hbd hne)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact mul_le_mul_left (ENNReal.div_le_div_right (mul_le_mul_right hpow _) _) _

private theorem complete : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ K : Set (Space n), IsConvexBody K → ∀ (r : ℝ), 0 < r →
    (∃ c : Space n, Metric.ball c r ⊆ K) →
    ∀ f : Space n → ℝ, LocallyLipschitz f →
    (⨅ z : ℝ, ∫⁻ x in K, ENNReal.ofReal |f x - z|) ≤
      ENNReal.ofReal C * (n : ENNReal) * (poincare (interior K)) ^ (1 / 2 : ℝ) /
        ENNReal.ofReal r *
        ∫⁻ x in K, ENNReal.ofReal (boundaryDistance K x * ‖fderiv ℝ f x‖) := by
  obtain ⟨C, hC, hCheeger⟩ := SongZhangKLS.cheeger_universal
  refine ⟨64 + 4 * C, by positivity, ?_⟩
  intro n hn K hK r hr hball f hf
  obtain ⟨c, hB⟩ := hball
  have hB' := interior_maximal hB Metric.isOpen_ball
  obtain ⟨z, hz⟩ := weighted_L1_open hn isOpen_interior (hK.2.1.subset interior_subset)
    hK.2.2.1.interior hr hB' hC hCheeger f hf
  have heq : boundaryDistance (interior K) = boundaryDistance K := by
    unfold boundaryDistance
    rw [frontier_interior hK.2.2.1 hK.2.2.2]
  rw [restrict_interior hK.2.2.1]
  rw [heq] at hz
  exact (iInf_le _ z).trans hz

end KV31Aux
end HitRunGaps.Spectral

open HitRunGaps.Spectral in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ K : Set (Space n), IsConvexBody K → ∀ (r : ℝ), 0 < r →
    (∃ c : Space n, Metric.ball c r ⊆ K) →
    ∀ f : Space n → ℝ, LocallyLipschitz f →
    (⨅ z : ℝ, ∫⁻ x in K, ENNReal.ofReal |f x - z|) ≤
      ENNReal.ofReal C * (n : ENNReal) * (poincare (interior K)) ^ (1 / 2 : ℝ) /
        ENNReal.ofReal r *
        ∫⁻ x in K, ENNReal.ofReal (boundaryDistance K x * ‖fderiv ℝ f x‖) :=
  HitRunGaps.Spectral.KV31Aux.complete
