-- Prove2me | solution 1 for SelfStructIS.LogEff.lemma_A_7
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:07:11.765049+00:00
-- url     : https://prove2.me/submissions/0108ead2-0057-42f4-bda6-4cc0a98e8563

import Mathlib
import Definitions.hex_4e.hex_09.Def_HeavyTailNV_Tail_Model
import Definitions.hex_37.hex_8f.Def_SelfStructIS_LogEff_Setting
import Definitions.hex_82.hex_35.Def_SelfStructIS_LogEff_Sampler
import Definitions.hex_d5.hex_e1.Def_SelfStructIS_LogEff_Tail

open MeasureTheory Filter Topology SelfStructIS.LogEff

namespace ExpoCE

noncomputable def f1 (t : ℝ) : ℝ := if 0 ≤ t then Real.exp (-t) else 0
noncomputable def fX (x : Fin 1 → ℝ) : ℝ := f1 (x 0)
noncomputable def ν : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (f1 t))
noncomputable def μ : Measure (Fin 1 → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (fX x))

lemma f1_meas : Measurable f1 :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) measurable_const

lemma fX_meas : Measurable fX := f1_meas.comp (measurable_pi_apply 0)

lemma f1_nonneg (t : ℝ) : 0 ≤ f1 t := by
  unfold f1; split_ifs <;> positivity

lemma μ_preimage (S : Set ℝ) (hS : MeasurableSet S) : μ {x | x 0 ∈ S} = ν S := by
  have hmp := volume_preserving_funUnique (Fin 1) ℝ
  have hA : MeasurableSet {x : Fin 1 → ℝ | x 0 ∈ S} := measurable_pi_apply 0 hS
  rw [μ, ν, withDensity_apply _ hA, withDensity_apply _ hS, ← lintegral_indicator hA,
    ← lintegral_indicator hS]
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rfl

lemma ν_Ioi {c : ℝ} (hc : 0 ≤ c) : ν (Set.Ioi c) = ENNReal.ofReal (Real.exp (-c)) := by
  rw [ν, withDensity_apply _ measurableSet_Ioi]
  rw [setLIntegral_congr_fun (g := fun t => ENNReal.ofReal (Real.exp (-t))) measurableSet_Ioi
    (fun t ht => by simp [f1, hc.trans (le_of_lt ht)])]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi c)
    (Eventually.of_forall (fun t => (Real.exp_pos _).le)), integral_exp_neg_Ioi]

lemma ν_Iio : ν (Set.Iio 0) = 0 := by
  rw [ν, withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Iio
    (fun t ht => by simp [f1, not_le.mpr (show t < 0 from ht)])]
  simp

lemma ν_Ici_eq_Ioi (c : ℝ) : ν (Set.Ici c) = ν (Set.Ioi c) := by
  have h : Set.Ioi c =ᵐ[ν] Set.Ici c :=
    (withDensity_absolutelyContinuous _ _).ae_le (Ioi_ae_eq_Ici (a := c))
  exact measure_congr h.symm

lemma ν_univ : ν Set.univ = 1 := by
  rw [← measure_add_measure_compl (measurableSet_Iio (a := (0 : ℝ))), ν_Iio, Set.compl_Iio,
    ν_Ici_eq_Ioi, ν_Ioi le_rfl]
  simp

lemma ν_Ioi' (c : ℝ) : ν (Set.Ioi c) = ENNReal.ofReal (Real.exp (-max c 0)) := by
  rcases le_or_gt 0 c with hc | hc
  · rw [max_eq_left hc, ν_Ioi hc]
  · rw [max_eq_right hc.le, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    apply le_antisymm
    · rw [← ν_univ]; exact measure_mono (Set.subset_univ _)
    · calc (1 : ENNReal) = ν (Set.Ici 0) := by rw [ν_Ici_eq_Ioi, ν_Ioi le_rfl]; simp
        _ ≤ ν (Set.Ioi c) := measure_mono (fun t ht => lt_of_lt_of_le hc ht)

instance : IsProbabilityMeasure μ := by
  constructor
  have := μ_preimage Set.univ MeasurableSet.univ
  simpa [ν_univ] using this

lemma fin1 (i : Fin 1) : i = 0 := Subsingleton.elim _ _

lemma survival_eq (i : Fin 1) (x : ℝ) : survival μ i x = Real.exp (-max x 0) := by
  rw [fin1 i]
  unfold survival
  have := μ_preimage (Set.Ioi x) measurableSet_Ioi
  simp only [Set.mem_Ioi] at this
  rw [this, ν_Ioi', ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma hazard_eq (i : Fin 1) : hazard μ i = fun x => max x 0 := by
  funext x
  unfold hazard; rw [survival_eq, Real.log_exp, neg_neg]

lemma pu_eq (u : ℝ) (hu : 0 ≤ u) : pu μ (fun x => x 0) u = ENNReal.ofReal (Real.exp (-u)) := by
  unfold pu
  have := μ_preimage (Set.Ici u) measurableSet_Ici
  simp only [Set.mem_Ici] at this
  rw [this, ν_Ici_eq_Ioi, ν_Ioi hu]

lemma ae_nonneg : ∀ᵐ x ∂μ, 0 ≤ x 0 := by
  rw [ae_iff]
  have := μ_preimage (Set.Iio 0) measurableSet_Iio
  simp only [Set.mem_Iio] at this
  simpa [not_le, this] using ν_Iio


lemma hazardVec_ae : hazardVec μ =ᵐ[μ] id := by
  filter_upwards [ae_nonneg] with x hx
  funext i
  simp only [hazardVec, hazard_eq, id]
  rw [fin1 i, max_eq_left hx]

noncomputable def pd (y : Fin 1 → ℝ) : ℝ := if 0 ≤ y 0 then 1 else 0
noncomputable def φd (y : Fin 1 → ℝ) : ℝ := y 0
noncomputable def Id1 (y : Fin 1 → ℝ) : ℝ := y 0

lemma h32 : Assumption32 μ pd φd Id1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_congr hazardVec_ae, Measure.map_id, μ]
    congr 1; funext y
    simp only [pd, φd, fX, f1]
    split_ifs <;> simp
  · intro y hy; exact hy 0
  · intro ys y hys hy _
    have h0 : Tendsto (fun n => ys n 0) atTop (𝓝 (y 0)) :=
      ((continuous_apply 0).tendsto y).comp hy
    refine ⟨?_, ?_, ?_⟩
    · refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp only [φd, Pi.smul_apply, smul_eq_mul]
      field_simp
    · refine Eventually.of_forall (fun n => ?_)
      have : 0 ≤ ((n : ℝ) • ys n) 0 := by
        simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (hys n 0)
      simp only [pd, if_pos this]; simp
    · intro ε _
      refine tendsto_const_nhds.congr' (Eventually.of_forall (fun n => ?_))
      have : 0 ≤ ((n : ℝ) • ys n) 0 := by
        simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (Nat.cast_nonneg _) (hys n 0)
      simp only [pd, if_pos this]; simp

lemma h31 : Assumption31 μ (fun _ => 1) := by
  intro i
  rw [hazard_eq]
  refine ⟨one_pos, by fun_prop, ⟨0, fun a ha b hb hab => ?_⟩, ?_, ?_⟩
  · simp only [Set.mem_Ioi] at ha hb
    simp [max_eq_left ha.le, max_eq_left hb.le, hab]
  · filter_upwards [eventually_gt_atTop 0] with x hx
    simp [hx]
  · intro t ht
    rw [Real.rpow_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [max_eq_left (by positivity), max_eq_left hx.le]
    field_simp

lemma h51 : Assumption51 μ := by
  refine ⟨1, one_pos, fun i => Or.inl ?_⟩
  rw [hazard_eq]
  exact (convexOn_id (convex_Ici 1)).sup (convexOn_const 0 (convex_Ici 1))

lemma qhat_tendsto : Tendsto (qhat μ) atTop (𝓝 (fun _ => 1)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hq : ∀ i, qinv μ i t = t := by
    intro i
    unfold qinv
    rw [hazard_eq]
    have : {x : ℝ | t ≤ max x 0} = Set.Ici t := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_Ici]
      constructor
      · intro h; rcases le_total x 0 with hx | hx
        · rw [max_eq_right hx] at h; linarith
        · rwa [max_eq_left hx] at h
      · intro h; exact h.trans (le_max_left _ _)
    rw [this, csInf_Ici]
  have hv : qvec μ (fun _ => t) = fun _ => t := by funext i; exact hq i
  unfold qhat qinfty
  rw [hv, pi_norm_const, Real.norm_eq_abs, abs_of_pos ht]
  funext i
  simp [ht.ne']

lemma h21 : Assumption21 μ (fun x => x 0) 1 (fun x => x 0) := by
  refine ⟨one_pos, ?_, ?_, ⟨fun _ => 1, fun _ => zero_le_one, one_pos⟩⟩
  · filter_upwards [eventually_ge_atTop 0] with u hu x _ hx i
    rw [fin1 i]; exact hu.trans hx
  · intro xs x _ hx
    have h0 : Tendsto (fun n => xs n 0) atTop (𝓝 (x 0)) :=
      ((continuous_apply 0).tendsto x).comp hx
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Pi.smul_apply, smul_eq_mul, Real.rpow_one]
    field_simp

lemma M2_eq (u : ℝ) (hu : 0 < u) :
    M2 μ fX (fun x => x 0) 1 KappaChoice.one u u = pu μ (fun x => x 0) u := by
  have huu : u / u = 1 := div_self hu.ne'
  have hT : ∀ x : Fin 1 → ℝ, Tmap KappaChoice.one 1 u u x = x := by
    intro x; funext i; simp [Tmap, huu]
  have hJ : ∀ x : Fin 1 → ℝ, Jac KappaChoice.one 1 u u x = 1 := by
    intro x; simp [Jac, Jtilde, huu]
  have hz : ∀ x, ENNReal.ofReal (zeta KappaChoice.one 1 fX (fun x => x 0) u u x ^ 2)
      = Set.indicator {x : Fin 1 → ℝ | u ≤ x 0} 1 x := by
    intro x
    simp only [zeta, hT, hJ, one_mul]
    by_cases hx : u ≤ x 0
    · have hpos : 0 < fX x := by
        simp only [fX, f1, if_pos (hu.le.trans hx)]; exact Real.exp_pos _
      simp [hx, hpos.ne']
    · simp [hx]
  unfold M2 pu
  simp_rw [hz]
  rw [lintegral_indicator_one (measurableSet_le measurable_const (measurable_pi_apply 0))]

lemma qinv_eq (i : Fin 1) {t : ℝ} (ht : 0 < t) : qinv μ i t = t := by
  unfold qinv
  rw [hazard_eq]
  have : {x : ℝ | t ≤ max x 0} = Set.Ici t := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_Ici]
    constructor
    · intro h; rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx] at h; linarith
      · rwa [max_eq_left hx] at h
    · intro h; exact h.trans (le_max_left _ _)
  rw [this, csInf_Ici]

lemma Tmap_self (u : ℝ) (hu : 0 < u) (x : Fin 1 → ℝ) : Tmap KappaChoice.one 1 u u x = x := by
  have huu : u / u = 1 := div_self hu.ne'
  funext i; simp [Tmap, huu]

lemma tfun_eq (u : ℝ) (hu : 0 < u) : tfun μ 1 u = u := by
  unfold tfun hazardMin
  simp only [div_one, Real.rpow_one, hazard_eq, ciInf_const, max_eq_left hu.le]

end ExpoCE
open Filter Topology Polynomial

namespace PathSV

noncomputable abbrev B := Module.Basis.ofVectorSpace ℚ ℝ
abbrev ιB := ↥(Module.Basis.ofVectorSpaceIndex ℚ ℝ)

instance : Infinite ιB := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have hc : Countable ℝ := by
    have : Countable (ιB →₀ ℚ) := inferInstance
    exact (B.repr.toEquiv).injective.countable
  exact Cardinal.not_countable_real (Set.countable_univ)

noncomputable def e : ℕ ↪ ιB := Infinite.natEmbedding ιB

/-- A `ℚ`-linear map `ℝ → ℚ[X]` sending the basis vector `B (e n)` to `X ^ n`. -/
noncomputable def g : ℝ →ₗ[ℚ] ℚ[X] :=
  B.constr ℚ (Function.extend e (fun n : ℕ => (X : ℚ[X]) ^ n) 0)

lemma g_w (n : ℕ) : g (B (e n)) = X ^ n := by
  simp only [g, Module.Basis.constr_basis]
  exact e.injective.extend_apply _ _ n

/-- The level of a real number. -/
noncomputable def lev (x : ℝ) : ℕ := (g x).natDegree

lemma lev_add_of_lt {x s : ℝ} (h : lev s < lev x) : lev (x + s) = lev x := by
  unfold lev at *
  rw [map_add]; exact natDegree_add_eq_left_of_natDegree_lt h

lemma lev_add_le {x s : ℝ} (hx : lev x ≤ lev s) : lev (x + s) ≤ lev s := by
  unfold lev at *
  rw [map_add]; exact (natDegree_add_le _ _).trans (max_le hx le_rfl)

lemma w_ne (n : ℕ) : B (e n) ≠ 0 := B.ne_zero _

lemma exists_Y (n : ℕ) : ∃ Y : ℝ, (n : ℝ) + 1 ≤ Y ∧ lev Y = n := by
  set w := B (e n)
  have hw : w ≠ 0 := w_ne n
  obtain ⟨N, hN⟩ := exists_nat_gt (((n : ℝ) + 1) / |w|)
  have hwpos : 0 < |w| := abs_pos.mpr hw
  set sg : ℚ := if 0 < w then 1 else -1
  have hsg : (sg : ℝ) * w = |w| := by
    by_cases h : 0 < w
    · simp [sg, h, abs_of_pos h]
    · simp [sg, h, abs_of_nonpos (not_lt.mp h)]
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) < ((n : ℝ) + 1) / |w| := by positivity
    linarith
  refine ⟨((N : ℚ) * sg) • w, ?_, ?_⟩
  · rw [Rat.smul_def]; push_cast
    rw [mul_assoc, hsg]
    rw [div_lt_iff₀ hwpos] at hN; linarith
  · unfold lev
    rw [map_smul, g_w, ← Polynomial.C_mul' ]
    apply natDegree_C_mul_X_pow
    have : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have : sg ≠ 0 := by simp only [sg]; split_ifs <;> norm_num
    positivity

noncomputable def Y (n : ℕ) : ℝ := (exists_Y n).choose
lemma Y_ge (n : ℕ) : (n : ℝ) + 1 ≤ Y n := (exists_Y n).choose_spec.1
lemma lev_Y (n : ℕ) : lev (Y n) = n := (exists_Y n).choose_spec.2

/-- tent of height `Y n` centred at `Y n` with slope `1/(n+1)`. -/
lemma Y_pos (n : ℕ) : 0 < Y n := by
  have := Y_ge n; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

noncomputable def tent (n : ℕ) (x : ℝ) : ℝ := max (Y n - |x - Y n| / ((n : ℝ) + 1)) 0

lemma tent_lip (n : ℕ) (a b : ℝ) : |tent n a - tent n b| ≤ |a - b| / ((n : ℝ) + 1) := by
  unfold tent
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [show Y n - |a - Y n| / ((n : ℝ) + 1) - (Y n - |b - Y n| / ((n : ℝ) + 1))
      = (|b - Y n| - |a - Y n|) / ((n : ℝ) + 1) by ring, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  have := abs_abs_sub_abs_le_abs_sub (b - Y n) (a - Y n)
  rw [abs_sub_comm a b]; simpa using this

lemma tent_zero (n : ℕ) (x : ℝ) (hx : Y n * ((n : ℝ) + 2) ≤ x) : tent n x = 0 := by
  unfold tent
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hY : 0 < Y n := Y_pos n
  apply max_eq_right
  rw [sub_nonpos, le_div_iff₀ hn]
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

lemma tent_Y (n : ℕ) : tent n (Y n) = Y n := by
  unfold tent
  have hY : 0 < Y n := Y_pos n
  simp [hY.le]

noncomputable def K (x : ℝ) : ℝ := tent (lev x) x

lemma K_Y (n : ℕ) : K (Y n) = Y n := by
  unfold K; rw [lev_Y, tent_Y]

/-- Uniform bound on the support of the tents of index `≤ J`. -/
noncomputable def R (J : ℕ) : ℝ := ∑ j ∈ Finset.range (J + 1), |Y j * ((j : ℝ) + 2)|

lemma tent_zero_of_le {J j : ℕ} (hj : j ≤ J) (x : ℝ) (hx : R J ≤ x) : tent j x = 0 := by
  apply tent_zero
  refine (le_abs_self _).trans (le_trans ?_ hx)
  unfold R
  exact Finset.single_le_sum (f := fun j => |Y j * ((j : ℝ) + 2)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

lemma K_incr (s : ℝ) : Tendsto (fun x => K (x + s) - K x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (|s| / ε)
  set J := max J₀ (lev s)
  refine ⟨R J + |s|, fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hx1 : R J ≤ x := by linarith [abs_nonneg s]
  have hx2 : R J ≤ x + s := by linarith [neg_abs_le s]
  unfold K
  by_cases hlt : lev s < lev x
  · rw [lev_add_of_lt hlt]
    by_cases hJ : lev x ≤ J
    · rw [tent_zero_of_le hJ _ hx1, tent_zero_of_le hJ _ hx2]; simpa using hε
    · push Not at hJ
      refine lt_of_le_of_lt (tent_lip _ _ _) ?_
      rw [show x + s - x = s by ring]
      have hJ0 : (J₀ : ℝ) < (lev x : ℝ) + 1 := by
        have : J₀ ≤ J := le_max_left _ _
        have : (J₀ : ℝ) ≤ (J : ℝ) := by exact_mod_cast this
        have : (J : ℝ) < lev x := by exact_mod_cast hJ
        linarith
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hJ₀
      nlinarith
  · push Not at hlt
    have h1 : lev x ≤ J := le_trans hlt (le_max_right _ _)
    have h2 : lev (x + s) ≤ J := le_trans (lev_add_le hlt) (le_max_right _ _)
    rw [tent_zero_of_le h1 _ hx1, tent_zero_of_le h2 _ hx2]; simpa using hε

lemma log_incr (s : ℝ) : Tendsto (fun x => Real.log (x + s) - Real.log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 + s / x) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := s)).div_atTop (tendsto_id (α := ℝ) (x := atTop)))
    simpa using this
  have h2 : Tendsto (fun x : ℝ => Real.log (1 + s / x)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [Function.comp_def] using this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (|s|)] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (abs_nonneg s) hx
  have hxs : 0 < x + s := by linarith [neg_abs_le s]
  rw [← Real.log_div hxs.ne' hx0.ne']
  congr 1; field_simp

noncomputable def k (x : ℝ) : ℝ := max (K x) (Real.log x)

lemma k_incr (s : ℝ) : Tendsto (fun x => k (x + s) - k x) atTop (𝓝 0) := by
  have h := (K_incr s).abs.add (log_incr s).abs
  simp only [abs_zero, add_zero] at h
  refine squeeze_zero_norm (fun x => ?_) h
  rw [Real.norm_eq_abs]; unfold k
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

lemma k_Y (n : ℕ) : k (Y n) = Y n := by
  unfold k; rw [K_Y]
  have hY : 0 < Y n := Y_pos n
  apply max_eq_left
  linarith [Real.log_le_sub_one_of_pos hY]

/-- The pathological slowly varying function. -/
noncomputable def ell (u : ℝ) : ℝ := Real.exp (k (Real.log u))

lemma ell_sv (t : ℝ) (ht : 0 < t) :
    Tendsto (fun x => ell (t * x) / ell x) atTop (𝓝 1) := by
  have h := ((k_incr (Real.log t)).comp Real.tendsto_log_atTop)
  have h2 := (Real.continuous_exp.tendsto 0).comp h
  rw [Real.exp_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp, ell]
  rw [Real.log_mul ht.ne' hx.ne', ← Real.exp_sub, add_comm]

lemma ell_pos (u : ℝ) : 0 < ell u := Real.exp_pos _

lemma ell_top : Tendsto ell atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop 1] with u hu
  have hl : 0 < Real.log u := Real.log_pos hu
  unfold ell k
  calc Real.log u = Real.exp (Real.log (Real.log u)) := (Real.exp_log hl).symm
    _ ≤ _ := Real.exp_le_exp.mpr (le_max_right _ _)

noncomputable def U (n : ℕ) : ℝ := Real.exp (Y n)

lemma ell_U (n : ℕ) : ell (U n) = U n := by
  unfold ell U; rw [Real.log_exp, k_Y]

lemma U_top : Tendsto U atTop atTop := by
  refine Real.tendsto_exp_atTop.comp (tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop)
  linarith [Y_ge n]

end PathSV



open MeasureTheory Filter Topology SelfStructIS.LogEff

theorem solution : ¬ (∀ (d : ℕ) (hd : 0 < d) (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (α : Fin d → ℝ) (h31 : Assumption31 μ α)
    (p φ I : (Fin d → ℝ) → ℝ) (h32 : Assumption32 μ p φ I)
    (ρ : ℝ) (hρ : 0 < ρ)
    (l : ℝ → ℝ) (hl_sv : SlowlyVarying l) (hl_top : Tendsto l atTop atTop),
    ∀ K : Set (Fin d → ℝ), IsCompact K → K ⊆ {q | ∀ i, 0 < q i} →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ q ∈ K,
        I q - ε ≤ aU μ (fun y => p y * Real.exp (-φ y)) .one ρ u (l u) q) := by
  intro h
  have hsv : SlowlyVarying PathSV.ell := by
    refine ⟨Eventually.of_forall PathSV.ell_pos, fun t ht => ?_⟩
    rw [Real.rpow_zero]; exact PathSV.ell_sv t ht
  have hev := h 1 one_pos ExpoCE.μ (fun _ => 1) ExpoCE.h31 ExpoCE.pd ExpoCE.φd ExpoCE.Id1
    ExpoCE.h32 1 one_pos PathSV.ell hsv PathSV.ell_top {fun _ => 1} isCompact_singleton
    (by intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq; intro i; exact one_pos)
    (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := (PathSV.U_top.eventually hev).exists
  set u := PathSV.U n with hu_def
  have hu : 0 < u := Real.exp_pos _
  have key := hn (fun _ => 1) rfl
  rw [PathSV.ell_U] at key
  have hT : Tmap KappaChoice.one 1 u u = (id : (Fin 1 → ℝ) → Fin 1 → ℝ) :=
    funext (ExpoCE.Tmap_self u hu)
  have hTinv : ∀ y : Fin 1 → ℝ, Tinv KappaChoice.one 1 u u y = y := by
    intro y
    have := Function.invFun_eq (f := Tmap KappaChoice.one 1 u u) (b := y) ⟨y, by rw [hT]; rfl⟩
    rw [hT] at this; unfold Tinv; rw [hT]; exact this
  have hpsi : psiU ExpoCE.μ KappaChoice.one 1 u u (tfun ExpoCE.μ 1 u • (fun _ => (1 : ℝ)))
      = tfun ExpoCE.μ 1 u • (fun _ => (1 : ℝ)) := by
    unfold psiU
    rw [hTinv, ExpoCE.tfun_eq u hu]
    funext i
    simp only [hazardVec, qvec, Pi.smul_apply, smul_eq_mul, mul_one, ExpoCE.hazard_eq]
    rw [ExpoCE.qinv_eq i hu, max_eq_left hu.le]
  have haU : aU ExpoCE.μ (fun y => ExpoCE.pd y * Real.exp (-ExpoCE.φd y)) KappaChoice.one 1 u u
      (fun _ => 1) = 0 := by
    unfold aU; rw [hpsi, sub_self, mul_zero]
  rw [haU] at key
  simp [ExpoCE.Id1] at key
  norm_num at key
