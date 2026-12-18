-- Prove2me | solution 1 for PersuasionStopping.CentralBank.tailCensor_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:04:20.915027+00:00
-- url     : https://prove2.me/submissions/4bd05ce9-dc1f-4443-833c-8286802adb9b

import Mathlib
import Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace TCPAux
open PersuasionStopping PersuasionStopping.CentralBank

/-! ### The density -/

lemma densExt_eq (dens : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : densExt dens x = dens x := by
  unfold densExt
  rw [min_eq_left hx.2, max_eq_right hx.1]

lemma proj_mem (x : ℝ) : max 0 (min x 1) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma densExt_cont (dens : ℝ → ℝ) (hd : IsRegularDensity dens) : Continuous (densExt dens) := by
  unfold densExt
  exact hd.1.comp_continuous (by fun_prop) proj_mem

lemma densExt_pos (dens : ℝ → ℝ) (hd : IsRegularDensity dens) (x : ℝ) : 0 < densExt dens x :=
  hd.2.1 _ (proj_mem x)

lemma prior_eq (dens : ℝ → ℝ) :
    priorOf dens = (volume.restrict (Icc (0:ℝ) 1)).withDensity
      (fun x => ((densExt dens x).toNNReal : ℝ≥0∞)) := by
  unfold priorOf
  apply withDensity_congr_ae
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
  simp only
  rw [densExt_eq dens hx]
  rfl

lemma setInt_prior (dens : ℝ → ℝ) (hd : IsRegularDensity dens) (G : ℝ → ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    ∫ x in A, G x ∂(priorOf dens) = ∫ x in A ∩ Icc 0 1, densExt dens x * G x := by
  rw [prior_eq, setIntegral_withDensity_eq_setIntegral_smul
    ((densExt_cont dens hd).measurable.real_toNNReal) G hA, Measure.restrict_restrict hA]
  refine setIntegral_congr_fun (hA.inter measurableSet_Icc) (fun x _ => ?_)
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (densExt_pos dens hd x).le]

lemma real_prior (dens : ℝ → ℝ) (hd : IsRegularDensity dens) {A : Set ℝ}
    (hA : MeasurableSet A) [IsFiniteMeasure (priorOf dens)] :
    (priorOf dens).real A = ∫ x in A ∩ Icc 0 1, densExt dens x := by
  have := setInt_prior dens hd (fun _ => (1:ℝ)) hA
  simp only [mul_one, setIntegral_const, smul_eq_mul] at this
  rw [← this]

/-- primitive -/
noncomputable def Phi (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, f y

lemma int_diff (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Icc (0:ℝ) 1 \ Icc a b, f x = Phi f a + Phi f 1 - Phi f b := by
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
  rw [setIntegral_sdiff measurableSet_Icc (hf.continuousOn.integrableOn_compact isCompact_Icc) hsub,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le hab]
  unfold Phi
  have := intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable (μ := volume) 0 b)
    (hf.intervalIntegrable 0 a)
  rw [← this]
  ring

lemma Phi_densExt (dens : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Phi (densExt dens) x = cdfOf dens x := by
  unfold Phi cdfOf
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [uIcc_of_le hx.1] at hy
  exact densExt_eq dens ⟨hy.1, hy.2.trans hx.2⟩

lemma Phi_densExt_one (dens : ℝ → ℝ) (hd : IsRegularDensity dens) :
    Phi (densExt dens) 1 = 1 := by
  rw [Phi_densExt dens ⟨by norm_num, le_rfl⟩]; exact hd.2.2

lemma Phi_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) : HasDerivAt (Phi f) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma Phi_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (Phi f) :=
  continuous_iff_continuousAt.2 fun x => (Phi_hasDerivAt f hf x).continuousAt

lemma Phi_zero (f : ℝ → ℝ) : Phi f 0 = 0 := by simp [Phi]

/-! ### Prior is a probability measure -/

lemma prior_prob (dens : ℝ → ℝ) (hd : IsRegularDensity dens) :
    IsProbabilityMeasure (priorOf dens) := by
  constructor
  have h1 : ∫ x in Icc (0:ℝ) 1, densExt dens x = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    exact Phi_densExt_one dens hd
  have h2 : ∫ x in Icc (0:ℝ) 1, densExt dens x = ∫ x in Icc (0:ℝ) 1, dens x :=
    setIntegral_congr_fun measurableSet_Icc (fun x hx => densExt_eq dens hx)
  unfold priorOf
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal, ← h2, h1, ENNReal.ofReal_one]
  · exact hd.1.integrableOn_compact isCompact_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => (hd.2.1 x hx).le)

lemma prior_supp (dens : ℝ → ℝ) : priorOf dens (Icc 0 1)ᶜ = 0 := by
  unfold priorOf
  exact withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply measurableSet_Icc.compl]; simp)

/-! ### Thresholds and revelation time -/

lemma ab_bounds {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ} (hsol : IsODE2Solution dens r T β0 α β)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ α t ∧ α t ≤ 1/2 ∧ 1/2 ≤ β t ∧ β t ≤ 1 := by
  obtain ⟨_, _, hαa, hβm, hbd, _, hαT, hβT, _⟩ := hsol
  have hTm : T ∈ Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
  refine ⟨?_, (hbd t ht).1, (hbd t ht).2, ?_⟩
  · rw [← hαT]; exact hαa ht hTm ht.2
  · rw [← hβT]; exact hβm ht hTm ht.2

lemma rev_mem {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ} (hsol : IsODE2Solution dens r T β0 α β)
    (hT : 0 < T) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    revTime α β T θ ∈ Icc 0 T ∧ α (revTime α β T θ) ≤ θ ∧ θ ≤ β (revTime α β T θ) := by
  obtain ⟨hαc, hβc, _, _, _, _, hαT, hβT, _⟩ := hsol
  have hc : IsClosed {t ∈ Icc 0 T | α t ≤ θ ∧ θ ≤ β t} := by
    have e : {t ∈ Icc 0 T | α t ≤ θ ∧ θ ≤ β t} =
        (Icc 0 T ∩ α ⁻¹' Iic θ) ∩ (Icc 0 T ∩ β ⁻¹' Ici θ) := by
      ext t; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iic, mem_Ici]; tauto
    rw [e]
    exact (hαc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).inter
      (hβc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hne : ({t ∈ Icc 0 T | α t ≤ θ ∧ θ ≤ β t} : Set ℝ).Nonempty :=
    ⟨T, ⟨hT.le, le_rfl⟩, by rw [hαT]; exact hθ.1, by rw [hβT]; exact hθ.2⟩
  have hbdd : BddBelow ({t ∈ Icc 0 T | α t ≤ θ ∧ θ ≤ β t} : Set ℝ) := ⟨0, fun t ht => ht.1.1⟩
  exact hc.csInf_mem hne hbdd

lemma rev_le_iff {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β)
    (hT : 0 < T) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc 0 T) :
    revTime α β T θ ≤ t ↔ α t ≤ θ ∧ θ ≤ β t := by
  obtain ⟨hm, h1, h2⟩ := rev_mem hsol hT hθ
  constructor
  · intro hle
    obtain ⟨_, _, hαa, hβm, _, _, _, _, _⟩ := hsol
    exact ⟨(hαa hm ht hle).trans h1, h2.trans (hβm hm ht hle)⟩
  · intro hab
    exact csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨ht, hab⟩

/-- the revelation time, set to `0` off `[0,1]` -/
noncomputable def hfun (α β : ℝ → ℝ) (T θ : ℝ) : ℝ :=
  if θ ∈ Icc (0:ℝ) 1 then revTime α β T θ else 0

lemma hfun_set {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    {θ | t < hfun α β T θ} = Icc 0 1 \ Icc (α t) (β t) := by
  ext θ
  rw [mem_setOf_eq, mem_diff]
  unfold hfun
  by_cases hθ : θ ∈ Icc (0:ℝ) 1
  · rw [if_pos hθ, ← not_le, rev_le_iff hsol hT hθ ht, mem_Icc]
    exact ⟨fun h => ⟨hθ, h⟩, fun h => h.2⟩
  · rw [if_neg hθ]
    constructor
    · intro h; exact absurd h (not_lt.2 ht.1)
    · intro h; exact absurd h.1 hθ

lemma hfun_set_ge {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {t : ℝ} (ht : T ≤ t) :
    {θ | t < hfun α β T θ} = ∅ := by
  ext θ
  simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt, hfun]
  split_ifs with hθ
  · exact (rev_mem hsol hT hθ).1.2.trans ht
  · exact hT.le.trans ht

lemma hfun_meas {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) : Measurable (hfun α β T) := by
  refine measurable_of_Ioi fun t => ?_
  change MeasurableSet {θ | t < hfun α β T θ}
  by_cases h0 : t < 0
  · have : {θ | t < hfun α β T θ} = univ := by
      ext θ
      simp only [mem_setOf_eq, mem_univ, iff_true, hfun]
      split_ifs with hθ
      · exact h0.trans_le (rev_mem hsol hT hθ).1.1
      · exact h0
    rw [this]; exact MeasurableSet.univ
  · by_cases h1 : t ≤ T
    · rw [hfun_set hsol hT ⟨not_lt.1 h0, h1⟩]
      exact measurableSet_Icc.diff measurableSet_Icc
    · rw [hfun_set_ge hsol hT (not_le.1 h1).le]; exact MeasurableSet.empty

lemma hfun_mem {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) (θ : ℝ) : hfun α β T θ ∈ Icc 0 T := by
  unfold hfun
  split_ifs with hθ
  · exact (rev_mem hsol hT hθ).1
  · exact ⟨le_rfl, hT.le⟩

lemma tail_eq (dens : ℝ → ℝ) (α β : ℝ → ℝ) (T : ℝ) :
    tailCensor dens α β T = (priorOf dens).map (fun θ => (θ, hfun α β T θ)) := by
  unfold tailCensor
  apply Measure.map_congr
  have : ∀ᵐ θ ∂(priorOf dens), θ ∈ Icc (0:ℝ) 1 := by
    rw [ae_iff]
    have := prior_supp dens
    simpa [compl_def] using this
  filter_upwards [this] with θ hθ
  simp [hfun, hθ]

/-! ### Standing, feasibility, MPS -/

lemma standing (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hθ : θlow ∈ Ico (0 : ℝ) 1)
    (hd : IsRegularDensity dens) (T Tbar : ℝ) (hT : 0 < T) (hTbar : T ≤ Tbar) :
    (model Tbar r θlow dens).Standing := by
  refine ⟨hT.trans_le hTbar, prior_prob dens hd, prior_supp dens, ⟨1, ?_⟩, ⟨Tbar, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨m, t⟩ ⟨hm, ht⟩
    simp only [model]
    have h1 : exp (-(r * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [ht.1])
    have h2 : max m (1/2) ≤ 1 := max_le hm.2 (by norm_num)
    have h3 : 0 ≤ max m (1/2) := le_max_of_le_right (by norm_num)
    rw [abs_of_nonneg (mul_nonneg (exp_pos _).le h3)]
    nlinarith [exp_pos (-(r * t))]
  · rintro ⟨m, t⟩ ⟨hm, ht⟩
    simp only [model]
    have ht' : t ∈ Icc 0 Tbar := ht
    rw [abs_mul]
    have h1 : |m - θlow| ≤ 1 := abs_le.2 ⟨by linarith [hθ.2, hm.1], by linarith [hθ.1, hm.2]⟩
    have h2 : |t| ≤ Tbar := by rw [abs_of_nonneg ht'.1]; exact ht'.2
    nlinarith [abs_nonneg (m - θlow), abs_nonneg t]
  · show Measurable (fun p : ℝ × ℝ => exp (-(r * p.2)) * max p.1 (1/2))
    fun_prop
  · show Measurable (fun p : ℝ × ℝ => (p.1 - θlow) * p.2)
    fun_prop
  · intro t _
    have := ((convexOn_id (convex_Icc (0:ℝ) 1)).sup
      (convexOn_const (1/2 : ℝ) (convex_Icc (0:ℝ) 1))).smul (exp_pos (-(r * t))).le
    refine ConvexOn.congr this (fun x _ => ?_)
    simp [model]
  · intro m _ t1 _ t2 _ h12
    simp only [model]
    have : exp (-(r * t2)) ≤ exp (-(r * t1)) := exp_le_exp.2 (by nlinarith)
    exact mul_le_mul_of_nonneg_right this (le_max_of_le_right (by norm_num))

lemma phi_meas {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) :
    Measurable (fun θ => (θ, hfun α β T θ)) :=
  measurable_id.prodMk (hfun_meas hsol hT)

lemma in_delta (r θlow : ℝ) (dens : ℝ → ℝ) (hd : IsRegularDensity dens) {T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) (Tbar : ℝ) (hTbar : T ≤ Tbar) :
    (model Tbar r θlow dens).InDeltaMu0 (tailCensor dens α β T) := by
  have hφ := phi_meas hsol hT
  have := prior_prob dens hd
  refine ⟨?_, ?_, ?_⟩
  · rw [tail_eq]; exact Measure.isProbabilityMeasure_map hφ.aemeasurable
  · have hD : MeasurableSet (model Tbar r θlow dens).Dm :=
      measurableSet_Icc.prod measurableSet_Icc
    rw [tail_eq, Measure.map_apply hφ hD.compl]
    refine measure_mono_null (fun θ hθ => ?_) (prior_supp dens)
    intro hθI
    apply hθ
    have := hfun_mem hsol hT θ
    exact ⟨hθI, this.1, this.2.trans hTbar⟩
  · rw [tail_eq, integral_map hφ.aemeasurable continuous_fst.aestronglyMeasurable]
    rfl

lemma tail_real {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (tailCensor dens α β T).real S =
      (priorOf dens).real ((fun θ => (θ, hfun α β T θ)) ⁻¹' S) := by
  rw [tail_eq, map_measureReal_apply (phi_meas hsol hT) hS]

lemma mps_zero (r θlow : ℝ) (dens : ℝ → ℝ) {T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) (Tbar m : ℝ) :
    (model Tbar r θlow dens).mpsSlack (tailCensor dens α β T) m = 0 := by
  unfold ContModel.mpsSlack
  have : ∀ x : ℝ, (model Tbar r θlow dens).μ0.real (Icc 0 x) -
      (tailCensor dens α β T).real (Icc 0 x ×ˢ univ) = 0 := by
    intro x
    rw [tail_real hsol hT (measurableSet_Icc.prod MeasurableSet.univ)]
    have e : (fun θ => (θ, hfun α β T θ)) ⁻¹' (Icc 0 x ×ˢ univ) = Icc 0 x := by
      ext θ; simp
    rw [e]; simp [model]
  simp [this]

lemma tail_ge {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {t : ℝ} (ht : T ≤ t) :
    (tailCensor dens α β T).real {p : ℝ × ℝ | t < p.2} = 0 := by
  rw [tail_real hsol hT (measurableSet_lt measurable_const measurable_snd)]
  have : (fun θ => (θ, hfun α β T θ)) ⁻¹' {p : ℝ × ℝ | t < p.2} = ∅ :=
    hfun_set_ge hsol hT ht
  rw [this]; simp

lemma tail_P {dens : ℝ → ℝ} (hd : IsRegularDensity dens) {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (tailCensor dens α β T).real {p : ℝ × ℝ | t < p.2} =
      cdfOf dens (α t) + 1 - cdfOf dens (β t) := by
  have := prior_prob dens hd
  rw [tail_real hsol hT (measurableSet_lt measurable_const measurable_snd)]
  have e : (fun θ => (θ, hfun α β T θ)) ⁻¹' {p : ℝ × ℝ | t < p.2} = Icc 0 1 \ Icc (α t) (β t) :=
    hfun_set hsol hT ht
  obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol ht
  rw [e, real_prior dens hd (measurableSet_Icc.diff measurableSet_Icc),
    inter_eq_left.2 diff_subset,
    int_diff _ (densExt_cont dens hd) h0 (by linarith) h3,
    Phi_densExt dens ⟨h0, by linarith⟩, Phi_densExt dens ⟨by linarith, h3⟩, Phi_densExt_one dens hd]

lemma tail_mean {dens : ℝ → ℝ} (hd : IsRegularDensity dens) {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂(tailCensor dens α β T) =
      Phi (fun x => densExt dens x * x) (α t) + Phi (fun x => densExt dens x * x) 1 -
        Phi (fun x => densExt dens x * x) (β t) := by
  rw [tail_eq, setIntegral_map (measurableSet_lt measurable_const measurable_snd)
    continuous_fst.aestronglyMeasurable (phi_meas hsol hT).aemeasurable]
  have e : (fun θ => (θ, hfun α β T θ)) ⁻¹' {p : ℝ × ℝ | t < p.2} = Icc 0 1 \ Icc (α t) (β t) :=
    hfun_set hsol hT ht
  obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol ht
  rw [e, setInt_prior dens hd _ (measurableSet_Icc.diff measurableSet_Icc),
    inter_eq_left.2 diff_subset]
  exact int_diff _ ((densExt_cont dens hd).mul continuous_id) h0 (by linarith) h3

/-! ### Fubini representation of the discounted tail integral -/

lemma exp_int (r t x : ℝ) :
    ∫ s in t..x, r * exp (-(r * s)) = exp (-(r * t)) - exp (-(r * x)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -exp (-(r * s)))]
  · ring
  · intro s _
    have h1 : HasDerivAt (fun s => -(r * s)) (-r) s := by
      simpa [neg_mul] using ((hasDerivAt_id s).const_mul (-r))
    have h2 := h1.exp.neg
    convert h2 using 1
    · funext x; simp
    · ring
  · exact (by fun_prop : Continuous fun s => r * exp (-(r * s))).intervalIntegrable _ _

lemma ind_int (r t T x : ℝ) (htx : t < x) (hxT : x ≤ T) :
    ∫ s in Ioc t T, (Iio x).indicator (fun s => r * exp (-(r * s))) s =
      exp (-(r * t)) - exp (-(r * x)) := by
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have e : Iio x ∩ Ioc t T = Ioo t x := by
    ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hxT⟩
  rw [e, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htx.le, exp_int]

lemma fubini_key (r : ℝ) (hr : 0 < r) (b hf : ℝ → ℝ) (hb : Continuous b) (hhf : Measurable hf)
    (t T : ℝ) (hA : {θ | t < hf θ} ⊆ Icc 0 1) (hle : ∀ θ, hf θ ≤ T) :
    ∫ θ in {θ | t < hf θ}, b θ * exp (-(r * hf θ)) =
      exp (-(r * t)) * (∫ θ in {θ | t < hf θ}, b θ) -
        ∫ s in Ioc t T, r * exp (-(r * s)) * ∫ θ in {θ | s < hf θ}, b θ := by
  have hAm : MeasurableSet {θ | t < hf θ} := measurableSet_lt measurable_const hhf
  have hbI : IntegrableOn b {θ | t < hf θ} :=
    (hb.continuousOn.integrableOn_compact isCompact_Icc).mono_set hA
  have hcI : Integrable (fun s => r * exp (-(r * s))) (volume.restrict (Ioc t T)) :=
    ((by fun_prop : Continuous fun s => r * exp (-(r * s))).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  set F : ℝ × ℝ → ℝ := fun z => if z.2 < hf z.1 then r * exp (-(r * z.2)) * b z.1 else 0 with hFdef
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_snd (hhf.comp measurable_fst)) (by fun_prop)
      measurable_const
  have hFi : Integrable F ((volume.restrict {θ | t < hf θ}).prod (volume.restrict (Ioc t T))) := by
    refine Integrable.mono' (hbI.norm.mul_prod hcI) hFm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    simp only [hFdef]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos (exp_pos _),
        Real.norm_eq_abs]
      apply le_of_eq; ring
    · simp only [norm_zero]
      exact mul_nonneg (norm_nonneg _) (mul_pos hr (exp_pos _)).le
  have step1 : ∀ θ ∈ {θ | t < hf θ}, ∫ s in Ioc t T, F (θ, s) =
      b θ * (exp (-(r * t)) - exp (-(r * hf θ))) := by
    intro θ hθ
    have e : ∀ s, F (θ, s) = (Iio (hf θ)).indicator (fun s => r * exp (-(r * s))) s * b θ := by
      intro s
      simp only [hFdef, indicator, mem_Iio]
      split_ifs <;> simp
    simp_rw [e]
    rw [integral_mul_const, ind_int r t T _ hθ (hle θ)]
    ring
  have step2 : ∫ θ in {θ | t < hf θ}, b θ * exp (-(r * hf θ)) =
      ∫ θ in {θ | t < hf θ}, (exp (-(r * t)) * b θ - ∫ s in Ioc t T, F (θ, s)) := by
    refine setIntegral_congr_fun hAm (fun θ hθ => ?_)
    rw [step1 θ hθ]; ring
  rw [step2, integral_sub (hbI.const_mul _) hFi.integral_prod_left, integral_const_mul]
  congr 1
  rw [integral_integral_swap (f := fun θ s => F (θ, s)) hFi]
  refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
  have e : ∀ θ, F (θ, s) = {θ | s < hf θ}.indicator (fun θ => r * exp (-(r * s)) * b θ) θ := by
    intro θ
    simp only [hFdef, indicator, mem_setOf_eq]
  simp_rw [e]
  rw [integral_indicator (measurableSet_lt measurable_const hhf),
    Measure.restrict_restrict (measurableSet_lt measurable_const hhf)]
  have : {θ | s < hf θ} ∩ {θ | t < hf θ} = {θ | s < hf θ} := by
    ext θ; simp only [mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hs.1.trans h⟩⟩
  rw [this, integral_const_mul]

/-! ### ODE identities -/

/-- clamp to `[0, T]` -/
noncomputable def cl (T s : ℝ) : ℝ := max 0 (min s T)

lemma cl_mem {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : cl T s ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma cl_eq {T s : ℝ} (hs : s ∈ Icc 0 T) : cl T s = s := by
  unfold cl; rw [min_eq_left hs.2, max_eq_right hs.1]

lemma exp_deriv (r u : ℝ) : HasDerivAt (fun s => exp (-(r * s))) (exp (-(r * u)) * -r) u := by
  have h1 : HasDerivAt (fun s => -(r * s)) (-r) u := by
    simpa [neg_mul] using ((hasDerivAt_id u).const_mul (-r))
  exact h1.exp

lemma clamp_cont {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Continuous (fun s => f (cl T s)) :=
  hf.comp_continuous (by unfold cl; fun_prop) (cl_mem hT)

lemma clamp_deriv {T : ℝ} {f : ℝ → ℝ} {f' u : ℝ} (hu : u ∈ Ioo 0 T) (hf : HasDerivAt f f' u) :
    HasDerivAt (fun s => f (cl T s)) f' u := by
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
  rw [cl_eq ⟨hs.1.le, hs.2.le⟩]

lemma zero_of_deriv (G : ℝ → ℝ) (T : ℝ) (hG : Continuous G) (hd : ∀ u ∈ Ioo 0 T, HasDerivAt G 0 u)
    (hT : G T = 0) : ∀ t ∈ Icc 0 T, G t = 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]; exact hT
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) h hG.continuousOn
      (fun x hx => hd x ⟨ht.1.trans_lt hx.1, hx.2⟩)
    have hne : T - t ≠ 0 := sub_ne_zero.2 (ne_of_gt h)
    rw [eq_div_iff hne, zero_mul, hT] at hc'
    linarith

lemma alg_mean (PA PB A B DA DB r : ℝ) (hDA : DA ≠ 0) (hA : 1/2 - A ≠ 0) :
    DA * A * (-((PA + 1 - PB) / (DA * (1/2 - A))) * r * B) - DB * B * ((B - A) / (1/2 - A) * r * B) -
      ((DA * (-((PA + 1 - PB) / (DA * (1/2 - A))) * r * B) - DB * ((B - A) / (1/2 - A) * r * B)) * B +
        (PA + 1 - PB) * ((B - A) / (1/2 - A) * r * B)) = 0 := by
  field_simp
  ring

lemma mean_identity {dens : ℝ → ℝ} (hd : IsRegularDensity dens) {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Phi (fun x => densExt dens x * x) (α t) + Phi (fun x => densExt dens x * x) 1 -
        Phi (fun x => densExt dens x * x) (β t) =
      (cdfOf dens (α t) + 1 - cdfOf dens (β t)) * β t := by
  have hsol' := hsol
  obtain ⟨hαc, hβc, _, _, _, hode, hαT, hβT, _⟩ := hsol
  have hDc : Continuous (densExt dens) := densExt_cont dens hd
  have hNc : Continuous (fun x => densExt dens x * x) := hDc.mul continuous_id
  have hac : Continuous (fun s => α (cl T s)) := clamp_cont hT.le hαc
  have hbc : Continuous (fun s => β (cl T s)) := clamp_cont hT.le hβc
  have hP1 := Phi_cont _ hNc
  have hP2 := Phi_cont _ hDc
  have hHc : Continuous (fun u => Phi (fun x => densExt dens x * x) (α (cl T u)) +
      Phi (fun x => densExt dens x * x) 1 - Phi (fun x => densExt dens x * x) (β (cl T u)) -
      (Phi (densExt dens) (α (cl T u)) + 1 - Phi (densExt dens) (β (cl T u))) * β (cl T u)) :=
    (((hP1.comp hac).add continuous_const).sub (hP1.comp hbc)).sub
      ((((hP2.comp hac).add continuous_const).sub (hP2.comp hbc)).mul hbc)
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hD1 : Phi (densExt dens) 1 = 1 := Phi_densExt_one dens hd
  have hHT := hHc
  have hderiv : ∀ u ∈ Ioo 0 T, HasDerivAt (fun u => Phi (fun x => densExt dens x * x) (α (cl T u)) +
      Phi (fun x => densExt dens x * x) 1 - Phi (fun x => densExt dens x * x) (β (cl T u)) -
      (Phi (densExt dens) (α (cl T u)) + 1 - Phi (densExt dens) (β (cl T u))) * β (cl T u)) 0 u := by
    intro u hu
    have huI : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
    obtain ⟨hlt, hα', hβ'⟩ := hode u hu
    obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol' huI
    have ha := clamp_deriv (T := T) hu hα'
    have hb := clamp_deriv (T := T) hu hβ'
    have hA := (Phi_hasDerivAt _ hNc (α (cl T u))).comp u ha
    have hB := (Phi_hasDerivAt _ hNc (β (cl T u))).comp u hb
    have hA2 := (Phi_hasDerivAt _ hDc (α (cl T u))).comp u ha
    have hB2 := (Phi_hasDerivAt _ hDc (β (cl T u))).comp u hb
    have hH := ((hA.add_const (Phi (fun x => densExt dens x * x) 1)).sub hB).sub
      (((hA2.add_const 1).sub hB2).mul hb)
    refine hH.congr_deriv ?_
    have hαI : α u ∈ Icc (0:ℝ) 1 := ⟨h0, by linarith⟩
    have hDa : densExt dens (α u) ≠ 0 := (densExt_pos dens hd _).ne'
    have hA0 : (1:ℝ)/2 - α u ≠ 0 := by linarith
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, cl_eq huI, alphaRHS, betaRHS]
    rw [← Phi_densExt dens hαI, ← Phi_densExt dens ⟨by linarith, h3⟩, ← densExt_eq dens hαI]
    linear_combination alg_mean (Phi (densExt dens) (α u)) (Phi (densExt dens) (β u)) (α u) (β u)
      (densExt dens (α u)) (densExt dens (β u)) r hDa hA0
  have hz := zero_of_deriv _ T hHc hderiv (by
    simp only [cl_eq hTT, hαT, hβT, Phi_zero, hD1]; ring) t ht
  obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol' ht
  simp only [cl_eq ht] at hz
  rw [Phi_densExt dens ⟨h0, by linarith⟩, Phi_densExt dens ⟨by linarith, h3⟩] at hz
  linarith

lemma alg_slack (PA PB A B DA DB r E WA W1 WB : ℝ) (hDA : DA ≠ 0) (hA : 1/2 - A ≠ 0) :
    E * -r * (WA + W1 - WB) +
      E * (DA * (1/2) * (-((PA + 1 - PB) / (DA * (1/2 - A))) * r * B) -
        DB * B * ((B - A) / (1/2 - A) * r * B)) -
      (0 - r * E * (WA + W1 - WB)) -
      (((DA * (-((PA + 1 - PB) / (DA * (1/2 - A))) * r * B) - DB * ((B - A) / (1/2 - A) * r * B)) * E +
          (PA + 1 - PB) * (E * -r)) * B +
        (PA + 1 - PB) * E * ((B - A) / (1/2 - A) * r * B)) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, A = 1/2 - k := ⟨1/2 - A, by ring⟩
  have hk : k ≠ 0 := by simpa using hA
  simp only [sub_sub_cancel]
  field_simp
  ring

/-- the clamped tail integral of `w = μ · max(·, 1/2)` -/
noncomputable def Wt (dens α β : ℝ → ℝ) (T s : ℝ) : ℝ :=
  Phi (fun x => densExt dens x * max x (1/2)) (α (cl T s)) +
    Phi (fun x => densExt dens x * max x (1/2)) 1 -
    Phi (fun x => densExt dens x * max x (1/2)) (β (cl T s))

lemma Wt_cont {dens : ℝ → ℝ} (hd : IsRegularDensity dens) {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) : Continuous (Wt dens α β T) := by
  have hwc : Continuous (fun x => densExt dens x * max x (1/2)) :=
    (densExt_cont dens hd).mul (continuous_id.max continuous_const)
  have hP := Phi_cont _ hwc
  have hac : Continuous (fun s => α (cl T s)) := clamp_cont hT.le hsol.1
  have hbc : Continuous (fun s => β (cl T s)) := clamp_cont hT.le hsol.2.1
  exact ((hP.comp hac).add continuous_const).sub (hP.comp hbc)

lemma slack_identity {dens : ℝ → ℝ} (hd : IsRegularDensity dens) {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    exp (-(r * t)) * Wt dens α β T t - ∫ s in t..T, r * exp (-(r * s)) * Wt dens α β T s =
      (cdfOf dens (α t) + 1 - cdfOf dens (β t)) * exp (-(r * t)) * β t := by
  have hsol' := hsol
  obtain ⟨hαc, hβc, _, _, _, hode, hαT, hβT, _⟩ := hsol
  have hDc : Continuous (densExt dens) := densExt_cont dens hd
  have hwc : Continuous (fun x => densExt dens x * max x (1/2)) :=
    hDc.mul (continuous_id.max continuous_const)
  have hac : Continuous (fun s => α (cl T s)) := clamp_cont hT.le hαc
  have hbc : Continuous (fun s => β (cl T s)) := clamp_cont hT.le hβc
  have hWc := Wt_cont hd hsol' hT
  have hcc : Continuous (fun s => r * exp (-(r * s)) * Wt dens α β T s) := by
    have : Continuous (fun s => r * exp (-(r * s))) := by fun_prop
    exact this.mul hWc
  have hPc := Phi_cont _ hcc
  have hP2 := Phi_cont _ hDc
  have hEc : Continuous (fun s => exp (-(r * s))) := by fun_prop
  have hGc : Continuous (fun u => exp (-(r * u)) * Wt dens α β T u -
      (Phi (fun s => r * exp (-(r * s)) * Wt dens α β T s) T -
        Phi (fun s => r * exp (-(r * s)) * Wt dens α β T s) u) -
      (Phi (densExt dens) (α (cl T u)) + 1 - Phi (densExt dens) (β (cl T u))) *
        exp (-(r * u)) * β (cl T u)) :=
    ((hEc.mul hWc).sub (continuous_const.sub hPc)).sub
      (((((hP2.comp hac).add continuous_const).sub (hP2.comp hbc)).mul hEc).mul hbc)
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hD1 : Phi (densExt dens) 1 = 1 := Phi_densExt_one dens hd
  have hderiv : ∀ u ∈ Ioo 0 T, HasDerivAt (fun u => exp (-(r * u)) * Wt dens α β T u -
      (Phi (fun s => r * exp (-(r * s)) * Wt dens α β T s) T -
        Phi (fun s => r * exp (-(r * s)) * Wt dens α β T s) u) -
      (Phi (densExt dens) (α (cl T u)) + 1 - Phi (densExt dens) (β (cl T u))) *
        exp (-(r * u)) * β (cl T u)) 0 u := by
    intro u hu
    have huI : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le⟩
    obtain ⟨hlt, hα', hβ'⟩ := hode u hu
    obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol' huI
    have ha := clamp_deriv (T := T) hu hα'
    have hb := clamp_deriv (T := T) hu hβ'
    have hA := (Phi_hasDerivAt _ hwc (α (cl T u))).comp u ha
    have hB := (Phi_hasDerivAt _ hwc (β (cl T u))).comp u hb
    have hW : HasDerivAt (Wt dens α β T) _ u :=
      (hA.add_const (Phi (fun x => densExt dens x * max x (1/2)) 1)).sub hB
    have hA2 := (Phi_hasDerivAt _ hDc (α (cl T u))).comp u ha
    have hB2 := (Phi_hasDerivAt _ hDc (β (cl T u))).comp u hb
    have hE := exp_deriv r u
    have hC := Phi_hasDerivAt _ hcc u
    have hG := ((hE.mul hW).sub ((hasDerivAt_const u
      (Phi (fun s => r * exp (-(r * s)) * Wt dens α β T s) T)).sub hC)).sub
      ((((hA2.add_const 1).sub hB2).mul hE).mul hb)
    refine hG.congr_deriv ?_
    have hαI : α u ∈ Icc (0:ℝ) 1 := ⟨h0, by linarith⟩
    have hDa : densExt dens (α u) ≠ 0 := (densExt_pos dens hd _).ne'
    have hA0 : (1:ℝ)/2 - α u ≠ 0 := by linarith
    have hm1 : max (α u) (1/2) = 1/2 := max_eq_right h1
    have hm2 : max (β u) (1/2) = β u := max_eq_left h2
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply, cl_eq huI, alphaRHS,
      betaRHS, Wt, hm1, hm2]
    rw [← Phi_densExt dens hαI, ← Phi_densExt dens ⟨by linarith, h3⟩, ← densExt_eq dens hαI]
    linear_combination alg_slack (Phi (densExt dens) (α u)) (Phi (densExt dens) (β u)) (α u) (β u)
      (densExt dens (α u)) (densExt dens (β u)) r (exp (-(r * u)))
      (Phi (fun x => densExt dens x * max x (1/2)) (α u))
      (Phi (fun x => densExt dens x * max x (1/2)) 1)
      (Phi (fun x => densExt dens x * max x (1/2)) (β u)) hDa hA0
  have hz := zero_of_deriv _ T hGc hderiv (by
    simp only [Wt, cl_eq hTT, hαT, hβT, Phi_zero, hD1]; ring) t ht
  obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol' ht
  simp only [cl_eq ht] at hz
  rw [Phi_densExt dens ⟨h0, by linarith⟩, Phi_densExt dens ⟨by linarith, h3⟩] at hz
  have hI : ∫ s in t..T, r * exp (-(r * s)) * Wt dens α β T s =
      Phi (fun s => r * exp (-(r * s)) * Wt dens α β T s) T -
        Phi (fun s => r * exp (-(r * s)) * Wt dens α β T s) t := by
    unfold Phi
    rw [intervalIntegral.integral_interval_sub_left (hcc.intervalIntegrable _ _)
      (hcc.intervalIntegrable _ _)]
  rw [hI]
  linarith

/-! ### Assembly of the tail integrals -/

lemma W_set {dens : ℝ → ℝ} (hd : IsRegularDensity dens) {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ θ in {θ | s < hfun α β T θ}, densExt dens θ * max θ (1/2) = Wt dens α β T s := by
  obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol hs
  have hwc : Continuous (fun x => densExt dens x * max x (1/2)) :=
    (densExt_cont dens hd).mul (continuous_id.max continuous_const)
  rw [hfun_set hsol hT hs, int_diff _ hwc h0 (by linarith) h3]
  simp only [Wt, cl_eq hs]

lemma tail_U {dens : ℝ → ℝ} (hd : IsRegularDensity dens) {r T β0 : ℝ} (hr : 0 < r) {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ p in {p : ℝ × ℝ | t < p.2}, exp (-(r * p.2)) * max p.1 (1/2) ∂(tailCensor dens α β T) =
      (cdfOf dens (α t) + 1 - cdfOf dens (β t)) * exp (-(r * t)) * β t := by
  rw [tail_eq, setIntegral_map (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop : Continuous fun p : ℝ × ℝ => exp (-(r * p.2)) * max p.1 (1/2)).aestronglyMeasurable
    (phi_meas hsol hT).aemeasurable]
  have hmeas : MeasurableSet {θ | t < hfun α β T θ} :=
    measurableSet_lt measurable_const (hfun_meas hsol hT)
  have hsub : {θ | t < hfun α β T θ} ⊆ Icc 0 1 := by
    rw [hfun_set hsol hT ht]; exact diff_subset
  change ∫ θ in {θ | t < hfun α β T θ}, exp (-(r * hfun α β T θ)) * max θ (1/2) ∂(priorOf dens) = _
  rw [setInt_prior dens hd _ hmeas, inter_eq_left.2 hsub]
  have e1 : ∫ θ in {θ | t < hfun α β T θ}, densExt dens θ * (exp (-(r * hfun α β T θ)) * max θ (1/2)) =
      ∫ θ in {θ | t < hfun α β T θ}, (densExt dens θ * max θ (1/2)) * exp (-(r * hfun α β T θ)) := by
    refine setIntegral_congr_fun hmeas (fun θ _ => ?_)
    ring
  have hwc : Continuous (fun x => densExt dens x * max x (1/2)) :=
    (densExt_cont dens hd).mul (continuous_id.max continuous_const)
  rw [e1, fubini_key r hr _ _ hwc
    (hfun_meas hsol hT) t T hsub (fun θ => (hfun_mem hsol hT θ).2), W_set hd hsol hT ht]
  have e2 : ∫ s in Ioc t T, r * exp (-(r * s)) *
      ∫ θ in {θ | s < hfun α β T θ}, densExt dens θ * max θ (1/2) =
      ∫ s in t..T, r * exp (-(r * s)) * Wt dens α β T s := by
    rw [intervalIntegral.integral_of_le ht.2]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    rw [W_set hd hsol hT ⟨ht.1.trans hs.1.le, hs.2⟩]
  rw [e2]
  exact slack_identity hd hsol hT ht

lemma beta_lt_one {dens : ℝ → ℝ} {r T β0 : ℝ} (hr : 0 < r) {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) : β t < 1 := by
  have hsol' := hsol
  obtain ⟨_, hβc, _, _, _, hode, _, hβT, _⟩ := hsol
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope β (fun u => betaRHS r (α u) (β u)) htT
    (hβc.mono (Icc_subset_Icc ht0 le_rfl))
    (fun x hx => (hode x ⟨ht0.trans_lt hx.1, hx.2⟩).2.2)
  have hcI : c ∈ Ioo 0 T := ⟨ht0.trans_lt hc.1, hc.2⟩
  obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol' ⟨hcI.1.le, hcI.2.le⟩
  have hlt := (hode c hcI).1
  have hpos : 0 < betaRHS r (α c) (β c) := by
    unfold betaRHS
    have : 0 < (β c - α c) / (1/2 - α c) := div_pos (by linarith) (by linarith)
    have : 0 < β c := by linarith
    positivity
  rw [hc', lt_div_iff₀ (by linarith), zero_mul, hβT] at hpos
  linarith

lemma P_pos {dens : ℝ → ℝ} (hd : IsRegularDensity dens) {r T β0 : ℝ} (hr : 0 < r) {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    0 < cdfOf dens (α t) + 1 - cdfOf dens (β t) := by
  obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol ⟨ht0, htT.le⟩
  have hb1 := beta_lt_one hr hsol ht0 htT
  rw [← Phi_densExt dens ⟨h0, by linarith⟩, ← Phi_densExt dens ⟨by linarith, h3⟩,
    ← Phi_densExt_one dens hd]
  have hDc := densExt_cont dens hd
  have hA : 0 ≤ Phi (densExt dens) (α t) :=
    intervalIntegral.integral_nonneg h0 (fun x _ => (densExt_pos dens hd x).le)
  have hB : 0 < Phi (densExt dens) 1 - Phi (densExt dens) (β t) := by
    unfold Phi
    rw [intervalIntegral.integral_interval_sub_left (hDc.intervalIntegrable _ _)
      (hDc.intervalIntegrable _ _)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hDc.intervalIntegrable _ _)
      (fun x _ => densExt_pos dens hd x) hb1
  linarith

lemma slack_zero (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hd : IsRegularDensity dens)
    {T β0 : ℝ} {α β : ℝ → ℝ} (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) (Tbar : ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    (model Tbar r θlow dens).slack (tailCensor dens α β T) t = 0 := by
  unfold ContModel.slack
  simp only [model]
  rcases lt_or_ge t T with htT | htT
  · have htI : t ∈ Icc 0 T := ⟨ht, htT.le⟩
    rw [tail_U hd hr hsol hT htI, tail_P hd hsol hT htI, tail_mean hd hsol hT htI,
      mean_identity hd hsol hT htI]
    have hP := P_pos hd hr hsol ht htT
    obtain ⟨h0, h1, h2, h3⟩ := ab_bounds hsol htI
    rw [mul_div_cancel_left₀ _ hP.ne', max_eq_left h2]
    ring
  · rw [tail_ge hsol hT htT]
    have h0 : tailCensor dens α β T {p : ℝ × ℝ | t < p.2} = 0 := by
      rw [tail_eq, Measure.map_apply (phi_meas hsol hT)
        (measurableSet_lt measurable_const measurable_snd)]
      have : (fun θ => (θ, hfun α β T θ)) ⁻¹' {p : ℝ × ℝ | t < p.2} = ∅ :=
        hfun_set_ge hsol hT htT
      rw [this, measure_empty]
    rw [setIntegral_measure_zero _ h0]
    ring

/-! ### Support -/

lemma support_point {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    (hfun α β T θ = 0 ∧ α 0 ≤ θ ∧ θ ≤ β 0) ∨
      (hfun α β T θ ∈ Icc 0 T ∧ (θ = α (hfun α β T θ) ∨ θ = β (hfun α β T θ))) := by
  have hh : hfun α β T θ = revTime α β T θ := by simp [hfun, hθ]
  rw [hh]
  obtain ⟨hm, h1, h2⟩ := rev_mem hsol hT hθ
  set τ := revTime α β T θ with hτ
  rcases eq_or_lt_of_le hm.1 with h0 | hpos
  · left
    rw [← h0] at h1 h2 ⊢
    exact ⟨rfl, h1, h2⟩
  · right
    refine ⟨hm, ?_⟩
    by_contra hne
    push Not at hne
    have ha : α τ < θ := lt_of_le_of_ne h1 (Ne.symm hne.1)
    have hb : θ < β τ := lt_of_le_of_ne h2 hne.2
    have hsubs : Ioo 0 τ ⊆ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2.le.trans hm.2⟩
    have hca : ContinuousWithinAt α (Ioo 0 τ) τ := (hsol.1 τ hm).mono hsubs
    have hcb : ContinuousWithinAt β (Ioo 0 τ) τ := (hsol.2.1 τ hm).mono hsubs
    have := right_nhdsWithin_Ioo_neBot hpos
    have e1 : ∀ᶠ x in 𝓝[Ioo 0 τ] τ, x ∈ Ioo 0 τ := self_mem_nhdsWithin
    obtain ⟨s, ⟨hs, hsa⟩, hsb⟩ := ((e1.and (hca.eventually (Iio_mem_nhds ha))).and
      (hcb.eventually (Ioi_mem_nhds hb))).exists
    have hle : τ ≤ s := csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨hsubs hs, hsa.le, hsb.le⟩
    exact absurd hs.2 (not_lt.2 hle)

lemma support_sub {dens : ℝ → ℝ} {r T β0 : ℝ} {α β : ℝ → ℝ}
    (hsol : IsODE2Solution dens r T β0 α β) (hT : 0 < T) (p : ℝ × ℝ)
    (hp : InSupport (tailCensor dens α β T) p) :
    (p.2 = 0 ∧ α 0 ≤ p.1 ∧ p.1 ≤ β 0) ∨ (p.2 ∈ Icc 0 T ∧ (p.1 = α p.2 ∨ p.1 = β p.2)) := by
  set K : Set (ℝ × ℝ) := {q | q.2 = 0 ∧ α 0 ≤ q.1 ∧ q.1 ≤ β 0} ∪
    ((univ ×ˢ Icc 0 T) ∩ (fun q : ℝ × ℝ => q.1 - α q.2) ⁻¹' {0}) ∪
    ((univ ×ˢ Icc 0 T) ∩ (fun q : ℝ × ℝ => q.1 - β q.2) ⁻¹' {0}) with hKdef
  have hmaps : MapsTo (fun q : ℝ × ℝ => q.2) (univ ×ˢ Icc 0 T) (Icc 0 T) := fun q hq => hq.2
  have hK : IsClosed K := by
    have hK1 : IsClosed {q : ℝ × ℝ | q.2 = 0 ∧ α 0 ≤ q.1 ∧ q.1 ≤ β 0} :=
      (isClosed_eq continuous_snd continuous_const).inter
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_fst continuous_const))
    refine (hK1.union ?_).union ?_
    · exact (continuousOn_fst.sub (hsol.1.comp continuousOn_snd hmaps)).preimage_isClosed_of_isClosed
        (isClosed_univ.prod isClosed_Icc) isClosed_singleton
    · exact (continuousOn_fst.sub (hsol.2.1.comp continuousOn_snd hmaps)).preimage_isClosed_of_isClosed
        (isClosed_univ.prod isClosed_Icc) isClosed_singleton
  have hnull : tailCensor dens α β T Kᶜ = 0 := by
    rw [tail_eq, Measure.map_apply (phi_meas hsol hT) hK.isOpen_compl.measurableSet]
    refine measure_mono_null (fun θ hθ => ?_) (prior_supp dens)
    intro hθI
    apply hθ
    rcases support_point hsol hT hθI with h | ⟨hm, h | h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨⟨mem_univ _, hm⟩, by simp [← h]⟩)
    · exact Or.inr ⟨⟨mem_univ _, hm⟩, by simp [← h]⟩
  have hpK : p ∈ K := by
    by_contra hpK
    have := hp Kᶜ (hK.isOpen_compl.mem_nhds hpK)
    rw [hnull] at this
    exact lt_irrefl _ this
  rcases hpK with (h | ⟨⟨_, hm⟩, h⟩) | ⟨⟨_, hm⟩, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hm, Or.inl (sub_eq_zero.1 h)⟩
  · exact Or.inr ⟨hm, Or.inr (sub_eq_zero.1 h)⟩

end TCPAux

open PersuasionStopping PersuasionStopping.CentralBank in
theorem solution (r θlow : ℝ) (dens : ℝ → ℝ) (hr : 0 < r) (hθ : θlow ∈ Ico (0 : ℝ) 1)
    (hdens : IsRegularDensity dens) (Tstar β0 : ℝ) (hT : 0 < Tstar) (α β : ℝ → ℝ)
    (hsol : IsODE2Solution dens r Tstar β0 α β) (Tbar : ℝ) (hTbar : Tstar ≤ Tbar) :
    (model Tbar r θlow dens).Standing ∧
    (model Tbar r θlow dens).InDeltaMu0 (tailCensor dens α β Tstar) ∧
    (∀ m, (model Tbar r θlow dens).mpsSlack (tailCensor dens α β Tstar) m = 0) ∧
    (∀ t, 0 ≤ t → (model Tbar r θlow dens).slack (tailCensor dens α β Tstar) t = 0) ∧
    (∀ t, 0 ≤ t → t < Tstar →
      (tailCensor dens α β Tstar).real {p : ℝ × ℝ | t < p.2} =
          cdfOf dens (α t) + 1 - cdfOf dens (β t) ∧
        0 < cdfOf dens (α t) + 1 - cdfOf dens (β t) ∧
        ∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂(tailCensor dens α β Tstar) =
          (cdfOf dens (α t) + 1 - cdfOf dens (β t)) * β t) ∧
    (∀ t, Tstar ≤ t → (tailCensor dens α β Tstar).real {p : ℝ × ℝ | t < p.2} = 0) ∧
    (∀ p, InSupport (tailCensor dens α β Tstar) p →
      (p.2 = 0 ∧ α 0 ≤ p.1 ∧ p.1 ≤ β 0) ∨
        (p.2 ∈ Icc 0 Tstar ∧ (p.1 = α p.2 ∨ p.1 = β p.2))) := by
  refine ⟨TCPAux.standing r θlow dens hr hθ hdens Tstar Tbar hT hTbar,
    TCPAux.in_delta r θlow dens hdens hsol hT Tbar hTbar,
    fun m => TCPAux.mps_zero r θlow dens hsol hT Tbar m,
    fun t ht => TCPAux.slack_zero r θlow dens hr hdens hsol hT Tbar t ht,
    fun t ht0 htT => ⟨TCPAux.tail_P hdens hsol hT ⟨ht0, htT.le⟩,
      TCPAux.P_pos hdens hr hsol ht0 htT,
      (TCPAux.tail_mean hdens hsol hT ⟨ht0, htT.le⟩).trans
        (TCPAux.mean_identity hdens hsol hT ⟨ht0, htT.le⟩)⟩,
    fun t ht => TCPAux.tail_ge hsol hT ht,
    fun p hp => TCPAux.support_sub hsol hT p hp⟩
