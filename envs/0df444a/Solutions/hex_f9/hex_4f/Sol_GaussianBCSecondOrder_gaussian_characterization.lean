-- Prove2me | solution 1 for GaussianBCSecondOrder.gaussian_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T16:21:06.947279+00:00
-- url     : https://prove2.me/submissions/bc1cd64e-2e27-4562-923f-b733d6cb16d5

import Mathlib
import Definitions.hex_5a.hex_89.Def_GaussianBCSecondOrder_Functions

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace GaussianBCSecondOrder

namespace GC

/-! ### The supremum of a tail function along a line -/

/-- `Qab F μ r = sup { F z₁ z₂ : z₁ + μ z₂ = r }`. -/
noncomputable def Qab (F : ℝ → ℝ → ℝ) (μ r : ℝ) : ℝ :=
  sSup ((fun z : ℝ × ℝ => F z.1 z.2) '' {z | z.1 + μ * z.2 = r})

section basic

variable {F : ℝ → ℝ → ℝ} {μ : ℝ}

theorem le_Qab (hF1 : ∀ a t, F a t ≤ 1) {a t r : ℝ} (h : a + μ * t = r) : F a t ≤ Qab F μ r :=
  le_csSup ⟨1, by rintro _ ⟨z, _, rfl⟩; exact hF1 _ _⟩ ⟨(a, t), h, rfl⟩

theorem Qab_le {r c : ℝ} (hbound : ∀ a t, a + μ * t = r → F a t ≤ c) : Qab F μ r ≤ c :=
  csSup_le (Set.Nonempty.image _ ⟨(r, 0), by simp⟩)
    (by rintro _ ⟨z, hz, rfl⟩; exact hbound _ _ hz)

theorem Qab_eq_of (hF1 : ∀ a t, F a t ≤ 1) {r c : ℝ}
    (hbound : ∀ a t, a + μ * t = r → F a t ≤ c)
    (hex : ∃ z : ℝ × ℝ, z.1 + μ * z.2 = r ∧ F z.1 z.2 = c) : Qab F μ r = c := by
  obtain ⟨z, hz, hc⟩ := hex
  exact le_antisymm (Qab_le hbound) (hc ▸ le_Qab hF1 hz)

end basic

/-- The properties of `Q` established in Proposition 2. -/
structure QPackage (F : ℝ → ℝ → ℝ) (μ : ℝ) : Prop where
  le_one : ∀ a t, F a t ≤ 1
  attained : ∀ r, ∃ z : ℝ × ℝ, z.1 + μ * z.2 = r ∧ F z.1 z.2 = Qab F μ r
  cont : Continuous (Qab F μ)
  anti : StrictAnti (Qab F μ)
  lim_bot : Tendsto (Qab F μ) Filter.atBot (𝓝 1)
  lim_top : Tendsto (Qab F μ) Filter.atTop (𝓝 0)

namespace QPackage

variable {F : ℝ → ℝ → ℝ} {μ : ℝ}

/-- A package obtained from an explicit formula for `Q`. -/
theorem of_explicit (h1 : ∀ a t, F a t ≤ 1) (q : ℝ → ℝ)
    (hle : ∀ a t, F a t ≤ q (a + μ * t))
    (hatt : ∀ r, ∃ z : ℝ × ℝ, z.1 + μ * z.2 = r ∧ F z.1 z.2 = q r)
    (hc : Continuous q) (ha : StrictAnti q) (hb : Tendsto q atBot (𝓝 1))
    (ht : Tendsto q atTop (𝓝 0)) : QPackage F μ ∧ Qab F μ = q := by
  have hq : Qab F μ = q := by
    funext r
    exact Qab_eq_of h1 (fun a t h => h ▸ hle a t) (hatt r)
  refine ⟨⟨h1, ?_, ?_, ?_, ?_, ?_⟩, hq⟩
  · intro r
    rw [hq]
    exact hatt r
  · rw [hq]; exact hc
  · rw [hq]; exact ha
  · rw [hq]; exact hb
  · rw [hq]; exact ht

/-- A package obtained from regularity of the tail function `F` (nondegenerate case). -/
theorem of_nondeg (hμ : 0 < μ) (h0 : ∀ a t, 0 ≤ F a t) (h1 : ∀ a t, F a t ≤ 1)
    (hcont : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ a a' t, |F a t - F a' t| ≤ L * |a - a'|)
    (h₁ h₂ : ℝ → ℝ) (hh₁ : ∀ a t, F a t ≤ h₁ a) (hh₂ : ∀ a t, F a t ≤ h₂ t)
    (hanti₁ : Antitone h₁) (hanti₂ : Antitone h₂)
    (hlim₁ : Tendsto h₁ atTop (𝓝 0)) (hlim₂ : Tendsto h₂ atTop (𝓝 0))
    (hlow : ∀ a t, h₁ a + h₂ t - 1 ≤ F a t)
    (hbot₁ : Tendsto h₁ atBot (𝓝 1)) (hbot₂ : Tendsto h₂ atBot (𝓝 1))
    (hstrict : ∀ a a' t, a' < a → F a t < F a' t) : QPackage F μ := by
  have hatt : ∀ r, ∃ z : ℝ × ℝ, z.1 + μ * z.2 = r ∧ F z.1 z.2 = Qab F μ r := by
    intro r
    have hφ : Continuous fun t : ℝ => F (r - μ * t) t :=
      hcont.comp (by fun_prop : Continuous fun t : ℝ => ((r - μ * t, t) : ℝ × ℝ))
    have hpos : 0 < F (r - μ * 0) 0 := lt_of_le_of_lt (h0 (r - μ * 0 + 1) 0)
      (hstrict _ _ 0 (by linarith))
    have hline : Tendsto (fun t : ℝ => r - μ * t) atBot atTop := by
      have h := tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot hμ)
      have h' := tendsto_atTop_add_const_left atBot r h
      refine h'.congr fun t => ?_
      simp [sub_eq_add_neg]
    have hev : ∀ᶠ t in cocompact ℝ, F (r - μ * t) t ≤ F (r - μ * 0) 0 := by
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      constructor
      · filter_upwards [(hlim₁.comp hline).eventually (eventually_lt_nhds hpos)] with t ht
        exact (hh₁ _ _).trans ht.le
      · filter_upwards [hlim₂.eventually (eventually_lt_nhds hpos)] with t ht
        exact (hh₂ _ _).trans ht.le
    obtain ⟨t, ht⟩ := hφ.exists_forall_ge' 0 hev
    refine ⟨(r - μ * t, t), by simp, ?_⟩
    refine le_antisymm (le_Qab h1 (by simp)) (Qab_le fun a t' h => ?_)
    have ha : a = r - μ * t' := by linarith
    rw [ha]
    exact ht t'
  have hstep : ∀ r r', Qab F μ r ≤ Qab F μ r' + L * |r - r'| := by
    intro r r'
    refine Qab_le fun a t h => ?_
    have h2 := hLip a (a + (r' - r)) t
    have h3 : |a - (a + (r' - r))| = |r - r'| := by
      congr 1
      ring
    rw [h3] at h2
    have h4 := le_Qab (F := F) (μ := μ) h1 (show a + (r' - r) + μ * t = r' by linarith)
    have h5 := (abs_le.1 h2).2
    linarith
  refine ⟨h1, hatt, ?_, ?_, ?_, ?_⟩
  · have hlip : LipschitzWith L.toNNReal (Qab F μ) := by
      refine LipschitzWith.of_dist_le_mul fun r r' => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL, abs_le]
      have h1 := hstep r r'
      have h2 := hstep r' r
      rw [abs_sub_comm] at h2
      constructor <;> linarith
    exact hlip.continuous
  · intro r r' hrr'
    obtain ⟨z, hz, hF⟩ := hatt r'
    rw [← hF]
    refine lt_of_lt_of_le (hstrict z.1 (z.1 - (r' - r)) z.2 (by linarith)) ?_
    exact le_Qab h1 (by linarith)
  · have hdiv1 : Tendsto (fun r : ℝ => r / 2) atBot atBot :=
      tendsto_id.atBot_div_const (by norm_num)
    have hdiv2 : Tendsto (fun r : ℝ => r / (2 * μ)) atBot atBot :=
      tendsto_id.atBot_div_const (by positivity)
    have hlow' : Tendsto (fun r : ℝ => h₁ (r / 2) + h₂ (r / (2 * μ)) - 1) atBot (𝓝 1) := by
      have := ((hbot₁.comp hdiv1).add (hbot₂.comp hdiv2)).sub_const 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow' tendsto_const_nhds
      (fun r => ?_) (fun r => Qab_le fun a t _ => h1 a t)
    refine (hlow _ _).trans (le_Qab h1 ?_)
    field_simp
    ring
  · have hdiv1 : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    have hdiv2 : Tendsto (fun r : ℝ => r / (2 * μ)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    have hup : Tendsto (fun r : ℝ => max (h₁ (r / 2)) (h₂ (r / (2 * μ)))) atTop (𝓝 0) := by
      have := (hlim₁.comp hdiv1).max (hlim₂.comp hdiv2)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun r => (h0 r 0).trans (le_Qab h1 (by simp))) (fun r => Qab_le fun a t h => ?_)
    by_cases hc : r / 2 ≤ a
    · exact ((hh₁ a t).trans (hanti₁ hc)).trans (le_max_left _ _)
    · push Not at hc
      have ht : r / (2 * μ) ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact ((hh₂ a t).trans (hanti₂ ht)).trans (le_max_right _ _)

variable (P : QPackage F μ)
include P

theorem lt_of_Q_lt {a b : ℝ} (h : Qab F μ a < Qab F μ b) : b < a := by
  by_contra h'
  push Not at h'
  exact absurd (P.anti.antitone h') (not_le.2 h)

theorem exists_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : ∃ r, Qab F μ r = y := by
  have h1 : ∃ a, Qab F μ a ≤ y :=
    ((P.lim_top.eventually (eventually_lt_nhds hy.1)).exists).imp fun _ h => h.le
  have h2 : ∃ b, y ≤ Qab F μ b :=
    ((P.lim_bot.eventually (eventually_gt_nhds hy.2)).exists).imp fun _ h => h.le
  exact mem_range_of_exists_le_of_exists_ge P.cont h1 h2

theorem Q_inv {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Qab F μ (Function.invFun (Qab F μ) (1 - ε)) = 1 - ε :=
  Function.invFun_eq (P.exists_eq ⟨by linarith [hε.2], by linarith [hε.1]⟩)

theorem inv_eq {ε r : ℝ} (h : Qab F μ r = 1 - ε) : Function.invFun (Qab F μ) (1 - ε) = r :=
  P.anti.injective (by rw [Function.invFun_eq ⟨r, h⟩, h])

theorem le_inv_iff {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {r : ℝ} :
    r ≤ Function.invFun (Qab F μ) (1 - ε) ↔ 1 - ε ≤ Qab F μ r := by
  have h := P.Q_inv hε
  constructor
  · intro hr
    calc 1 - ε = Qab F μ (Function.invFun (Qab F μ) (1 - ε)) := h.symm
      _ ≤ Qab F μ r := P.anti.antitone hr
  · intro hr
    by_contra hlt
    push Not at hlt
    have := P.anti hlt
    linarith

theorem isGreatest {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IsGreatest ((fun z : ℝ × ℝ => z.1 + μ * z.2) '' {z | 1 - ε ≤ F z.1 z.2})
      (Function.invFun (Qab F μ) (1 - ε)) := by
  constructor
  · obtain ⟨z, hz, hF⟩ := P.attained (Function.invFun (Qab F μ) (1 - ε))
    refine ⟨z, ?_, hz⟩
    change 1 - ε ≤ F z.1 z.2
    rw [hF, P.Q_inv hε]
  · rintro _ ⟨z, hz, rfl⟩
    exact (P.le_inv_iff hε).2 (le_trans hz (le_Qab P.le_one rfl))

theorem mem_halfspace_iff {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    r ≤ Function.invFun (Qab F μ) (1 - ε) ↔
      ∃ z : ℝ × ℝ, z.1 + μ * z.2 = r ∧ 1 - ε ≤ F z.1 z.2 := by
  rw [P.le_inv_iff hε]
  constructor
  · intro h
    obtain ⟨z, hz, hF⟩ := P.attained r
    exact ⟨z, hz, hF ▸ h⟩
  · rintro ⟨z, hz, h⟩
    exact h.trans (le_Qab P.le_one hz)

theorem continuousOn_inv :
    ContinuousOn (fun ε => Function.invFun (Qab F μ) (1 - ε)) (Ioo (0 : ℝ) 1) := by
  intro ε₀ hε₀
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  have h0 := P.Q_inv hε₀
  have ha : Qab F μ (Function.invFun (Qab F μ) (1 - ε₀) + η) <
      Qab F μ (Function.invFun (Qab F μ) (1 - ε₀)) := P.anti (by linarith)
  have hb : Qab F μ (Function.invFun (Qab F μ) (1 - ε₀)) <
      Qab F μ (Function.invFun (Qab F μ) (1 - ε₀) - η) := P.anti (by linarith)
  refine ⟨min (ε₀ - (1 - Qab F μ (Function.invFun (Qab F μ) (1 - ε₀) - η)))
    ((1 - Qab F μ (Function.invFun (Qab F μ) (1 - ε₀) + η)) - ε₀),
    lt_min (by linarith) (by linarith), ?_⟩
  intro ε hε hd
  rw [Real.dist_eq] at hd ⊢
  obtain ⟨hd1, hd2⟩ := lt_min_iff.1 hd
  have hd1' := abs_lt.1 hd1
  have hd2' := abs_lt.1 hd2
  have hQ := P.Q_inv hε
  have h1 : Function.invFun (Qab F μ) (1 - ε) < Function.invFun (Qab F μ) (1 - ε₀) + η :=
    P.lt_of_Q_lt (by linarith)
  have h2 : Function.invFun (Qab F μ) (1 - ε₀) - η < Function.invFun (Qab F μ) (1 - ε) :=
    P.lt_of_Q_lt (by linarith)
  rw [abs_lt]
  constructor <;> linarith

end QPackage

/-! ### The standard Gaussian distribution function -/

theorem Phi_eq_cdf (x : ℝ) : Phi x = cdf (gaussianReal 0 1) x := (cdf_eq_real _ x).symm

theorem Phi_mono : Monotone Phi := fun x y h => by
  rw [Phi_eq_cdf, Phi_eq_cdf]
  exact monotone_cdf _ h

theorem Phi_nonneg (x : ℝ) : 0 ≤ Phi x := measureReal_nonneg

theorem Phi_le_one (x : ℝ) : Phi x ≤ 1 := measureReal_le_one

theorem Phi_tendsto_atBot : Tendsto Phi atBot (𝓝 0) :=
  (tendsto_cdf_atBot (gaussianReal 0 1)).congr fun x => (Phi_eq_cdf x).symm

theorem Phi_tendsto_atTop : Tendsto Phi atTop (𝓝 1) :=
  (tendsto_cdf_atTop (gaussianReal 0 1)).congr fun x => (Phi_eq_cdf x).symm

theorem Phi_sub (x y : ℝ) (h : x ≤ y) : Phi y - Phi x = (gaussianReal 0 1).real (Ioc x y) := by
  unfold Phi
  have hu : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic h).symm
  rw [hu, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  ring

theorem gaussianPDF_le_one (t : ℝ) : gaussianPDF 0 1 t ≤ 1 := by
  rw [gaussianPDF]
  refine ENNReal.ofReal_le_one.2 ?_
  rw [gaussianPDFReal]
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
    rw [Real.one_le_sqrt]
    have := Real.pi_gt_three
    simp
    linarith
  have h2 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h3 : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) := by positivity
    rw [neg_div]
    linarith
  have h4 : 0 ≤ Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := (Real.exp_pos _).le
  have h5 : 0 ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ := by positivity
  calc _ ≤ 1 * 1 := mul_le_mul h2 h3 h4 zero_le_one
    _ = 1 := one_mul 1

theorem Phi_sub_le (x y : ℝ) (h : x ≤ y) : Phi y - Phi x ≤ y - x := by
  rw [Phi_sub x y h]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  rw [gaussianReal_apply 0 one_ne_zero, ← Real.volume_Ioc]
  calc ∫⁻ t in Ioc x y, gaussianPDF 0 1 t ≤ ∫⁻ _ in Ioc x y, 1 :=
        lintegral_mono fun t => gaussianPDF_le_one t
    _ = volume (Ioc x y) := setLIntegral_one _

theorem Phi_abs_sub_le (x y : ℝ) : |Phi x - Phi y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 (Phi_mono h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact Phi_sub_le x y h
  · rw [abs_of_nonneg (sub_nonneg.2 (Phi_mono h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact Phi_sub_le y x h

theorem Phi_continuous : Continuous Phi := by
  have : LipschitzWith 1 Phi := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    simpa using Phi_abs_sub_le x y
  exact this.continuous

theorem gauss_Ioo_pos {x y : ℝ} (h : x < y) : 0 < (gaussianReal 0 1) (Ioo x y) := by
  rw [pos_iff_ne_zero]
  intro h0
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal)) h0
  rw [Real.volume_Ioo] at this
  simp at this
  linarith

theorem Phi_strictMono : StrictMono Phi := by
  intro x y h
  have h1 := Phi_sub x y h.le
  have h2 : 0 < (gaussianReal 0 1).real (Ioc x y) :=
    ENNReal.toReal_pos (lt_of_lt_of_le (gauss_Ioo_pos h) (measure_mono Ioo_subset_Ioc_self)).ne'
      (measure_ne_top _ _)
  linarith

theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt (Phi_nonneg (x - 1)) (Phi_strictMono (by linarith))

theorem Phi_lt_one (x : ℝ) : Phi x < 1 :=
  lt_of_lt_of_le (Phi_strictMono (by linarith : x < x + 1)) (Phi_le_one (x + 1))

theorem gauss_singleton (x : ℝ) : (gaussianReal 0 1) {x} = 0 :=
  gaussianReal_absolutelyContinuous 0 (one_ne_zero (α := NNReal)) Real.volume_singleton

/-- `Pr(G ≥ x) = Φ(-x)` for a standard Gaussian `G`. -/
theorem gauss_Ici (x : ℝ) : (gaussianReal 0 1).real (Ici x) = Phi (-x) := by
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h : (gaussianReal 0 1) (Iic (-x)) = (gaussianReal 0 1) (Ici x) := by
    conv_lhs => rw [← hm]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1
    ext t
    simp
  unfold Phi Measure.real
  rw [h]

theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  rw [← gauss_Ici]
  have h1 : (gaussianReal 0 1) (Ici x) = (gaussianReal 0 1) (Ioi x) := by
    refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
    have hu : Ici x = {x} ∪ Ioi x := by
      ext t
      simp [le_iff_eq_or_lt]
    rw [hu]
    refine (measure_union_le _ _).trans ?_
    rw [gauss_singleton, zero_add]
  have h2 : (gaussianReal 0 1).real (Ioi x) = 1 - (gaussianReal 0 1).real (Iic x) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]
    simp
  unfold Phi
  rw [← h2]
  unfold Measure.real
  rw [h1]

theorem Phi_PhiInv {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : Phi (PhiInv ε) = ε := by
  have h1 : ∃ a, Phi a ≤ ε :=
    ((Phi_tendsto_atBot.eventually (eventually_lt_nhds hε.1)).exists).imp fun _ h => h.le
  have h2 : ∃ b, ε ≤ Phi b :=
    ((Phi_tendsto_atTop.eventually (eventually_gt_nhds hε.2)).exists).imp fun _ h => h.le
  exact Function.invFun_eq (mem_range_of_exists_le_of_exists_ge Phi_continuous h1 h2)

theorem PhiInv_Phi (x : ℝ) : PhiInv (Phi x) = x :=
  Function.leftInverse_invFun Phi_strictMono.injective x

/-! ### Tails of a scaled standard Gaussian -/

/-- `tail s z = Pr(s G ≥ z)` for a standard Gaussian `G`. -/
noncomputable def tail (s z : ℝ) : ℝ := (gaussianReal 0 1).real {x | z ≤ s * x}

theorem tail_pos {s : ℝ} (hs : 0 < s) (z : ℝ) : tail s z = Phi (-(z / s)) := by
  rw [← gauss_Ici]
  unfold tail
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_Ici]
  rw [div_le_iff₀' hs]

theorem tail_zero (z : ℝ) : tail 0 z = if z ≤ 0 then 1 else 0 := by
  unfold tail
  split_ifs with h
  · have : {x : ℝ | z ≤ 0 * x} = univ := by
      ext x
      simp [h]
    rw [this]
    simp
  · have : {x : ℝ | z ≤ 0 * x} = ∅ := by
      ext x
      simp [h]
    rw [this]
    simp

/-! ### Scaled Gaussian distribution functions -/

theorem PhiS_strictAnti {σ : ℝ} (hσ : 0 < σ) : StrictAnti fun r : ℝ => Phi (-(r / σ)) := by
  intro a b hab
  apply Phi_strictMono
  have : a / σ < b / σ := div_lt_div_of_pos_right hab hσ
  linarith

theorem PhiS_continuous (σ : ℝ) : Continuous fun r : ℝ => Phi (-(r / σ)) :=
  Phi_continuous.comp (by fun_prop)

theorem PhiS_atTop {σ : ℝ} (hσ : 0 < σ) : Tendsto (fun r : ℝ => Phi (-(r / σ))) atTop (𝓝 0) :=
  Phi_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hσ))

theorem PhiS_atBot {σ : ℝ} (hσ : 0 < σ) : Tendsto (fun r : ℝ => Phi (-(r / σ))) atBot (𝓝 1) :=
  Phi_tendsto_atTop.comp (tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_div_const hσ))

theorem PhiS_lip {σ : ℝ} (hσ : 0 < σ) (a a' : ℝ) :
    |Phi (-(a / σ)) - Phi (-(a' / σ))| ≤ 1 / σ * |a - a'| := by
  refine (Phi_abs_sub_le _ _).trans (le_of_eq ?_)
  have : -(a / σ) - -(a' / σ) = -((a - a') / σ) := by ring
  rw [this, abs_neg, abs_div, abs_of_pos hσ]
  ring

/-! ### Tail functions of a pair of random variables -/

section tails

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ)

/-- Joint upper tail `Pr(X ≥ a, Y ≥ t)`. -/
noncomputable def FT (a t : ℝ) : ℝ := P.real {w | a ≤ X w ∧ t ≤ Y w}

/-- Upper tail `Pr(X ≥ a)`. -/
noncomputable def HT (a : ℝ) : ℝ := P.real {w | a ≤ X w}

theorem FT_nonneg (a t : ℝ) : 0 ≤ FT P X Y a t := measureReal_nonneg

theorem FT_le_one (a t : ℝ) : FT P X Y a t ≤ 1 := measureReal_le_one

theorem FT_le_left (a t : ℝ) : FT P X Y a t ≤ HT P X a :=
  measureReal_mono (fun _ h => h.1) (measure_ne_top _ _)

theorem FT_le_right (a t : ℝ) : FT P X Y a t ≤ HT P Y t :=
  measureReal_mono (fun _ h => h.2) (measure_ne_top _ _)

theorem FT_comm (a t : ℝ) : FT P X Y a t = FT P Y X t a := by
  unfold FT
  congr 1
  ext w
  exact and_comm

theorem FT_anti_left {a a' : ℝ} (h : a ≤ a') (t : ℝ) : FT P X Y a' t ≤ FT P X Y a t :=
  measureReal_mono (fun _ hw => ⟨h.trans hw.1, hw.2⟩) (measure_ne_top _ _)

theorem HT_anti : Antitone (HT P X) := fun _ _ h =>
  measureReal_mono (fun _ hw => h.trans hw) (measure_ne_top _ _)

theorem FT_lower (_hX : Measurable X) (hY : Measurable Y) (a t : ℝ) :
    HT P X a + HT P Y t - 1 ≤ FT P X Y a t := by
  have hB : MeasurableSet {w | t ≤ Y w} := measurableSet_le measurable_const hY
  have h := measureReal_union_add_inter (μ := P) (s := {w | a ≤ X w}) hB
  have h1 : P.real ({w | a ≤ X w} ∪ {w | t ≤ Y w}) ≤ 1 := measureReal_le_one
  have h2 : ({w | a ≤ X w} ∩ {w | t ≤ Y w}) = {w | a ≤ X w ∧ t ≤ Y w} := rfl
  unfold FT HT
  rw [← h2]
  linarith

theorem FT_sub_le (hX : Measurable X) {a a' : ℝ} (h : a ≤ a') (t : ℝ) :
    FT P X Y a t - FT P X Y a' t ≤ HT P X a - HT P X a' := by
  have hD : MeasurableSet {w | a ≤ X w ∧ X w < a'} :=
    (measurableSet_le measurable_const hX).inter (measurableSet_lt hX measurable_const)
  have h1 : HT P X a = HT P X a' + P.real {w | a ≤ X w ∧ X w < a'} := by
    unfold HT
    have hu : {w | a ≤ X w} = {w | a' ≤ X w} ∪ {w | a ≤ X w ∧ X w < a'} := by
      ext w
      constructor
      · intro hw
        by_cases hc : a' ≤ X w
        · exact Or.inl hc
        · exact Or.inr ⟨hw, lt_of_not_ge hc⟩
      · rintro (hw | hw)
        · exact h.trans hw
        · exact hw.1
    have hdisj : Disjoint {w | a' ≤ X w} {w | a ≤ X w ∧ X w < a'} :=
      Set.disjoint_left.2 fun w hw hw' => not_lt.2 hw hw'.2
    conv_lhs => rw [hu]
    exact measureReal_union hdisj hD
  have h2 : FT P X Y a t ≤ FT P X Y a' t + P.real {w | a ≤ X w ∧ X w < a'} := by
    unfold FT
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro w hw
    by_cases hc : a' ≤ X w
    · exact Or.inl ⟨hc, hw.2⟩
    · exact Or.inr ⟨hw.1, lt_of_not_ge hc⟩
  linarith

theorem FT_abs_left (hX : Measurable X) (a a' t : ℝ) :
    |FT P X Y a t - FT P X Y a' t| ≤ |HT P X a - HT P X a'| := by
  rcases le_total a a' with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (FT_anti_left P X Y h t)),
      abs_of_nonneg (sub_nonneg.2 (HT_anti P X h))]
    exact FT_sub_le P X Y hX h t
  · rw [abs_sub_comm, abs_sub_comm (HT P X a),
      abs_of_nonneg (sub_nonneg.2 (FT_anti_left P X Y h t)),
      abs_of_nonneg (sub_nonneg.2 (HT_anti P X h))]
    exact FT_sub_le P X Y hX h t

theorem FT_abs_right (hY : Measurable Y) (a t t' : ℝ) :
    |FT P X Y a t - FT P X Y a t'| ≤ |HT P Y t - HT P Y t'| := by
  rw [FT_comm P X Y a t, FT_comm P X Y a t']
  exact FT_abs_left P Y X hY t t' a

end tails

/-! ### An explicit representation of centered bivariate Gaussian laws -/

/-- The plane `ℝ²` as a Euclidean space. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The covariance matrix of `(q G₀, c G₀ + s G₁)` for independent standard Gaussians. -/
noncomputable def M (q c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q ^ 2, c * q; c * q, c ^ 2 + s ^ 2]

theorem M_posSemidef (q c s : ℝ) : (M q c s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose]
  · simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (q * x 0 + c * x 1), sq_nonneg (s * x 1)]

/-- The law of two independent standard Gaussians. -/
noncomputable def G2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure G2 := by
  unfold G2
  infer_instance

/-- The linear map `(g₀, g₁) ↦ (q g₀, c g₀ + s g₁)`. -/
noncomputable def lin (q c s : ℝ) (g : Fin 2 → ℝ) : E2 :=
  WithLp.toLp 2 ![q * g 0, c * g 0 + s * g 1]

theorem measurable_lin (q c s : ℝ) : Measurable (lin q c s) := by
  unfold lin
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem rep (q c s : ℝ) : multivariateGaussian (0 : E2) (M q c s) = G2.map (lin q c s) := by
  have hm : Measurable (lin q c s) := measurable_lin q c s
  have : IsProbabilityMeasure (G2.map (lin q c s)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun (E := E2)
  ext t
  rw [charFun_multivariateGaussian (M_posSemidef q c s), charFun_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  have key : ∫ g, Complex.exp (↑(inner ℝ (lin q c s g) t) * Complex.I) ∂G2 =
      charFun (G2.map (WithLp.toLp 2)) (WithLp.toLp 2 ![q * t 0 + c * t 1, s * t 1]) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    ext g
    congr 2
    simp [lin, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [key]
  unfold G2
  rw [charFun_pi]
  simp [Fin.prod_univ_two, charFun_gaussianReal, M, dotProduct, Matrix.mulVec]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Joint upper tail of the centered Gaussian law with covariance `M q c s`. -/
noncomputable def UT (q c s a t : ℝ) : ℝ :=
  (multivariateGaussian (0 : E2) (M q c s)).real {w | a ≤ w 0 ∧ t ≤ w 1}

theorem measurableSet_quadrant (a t : ℝ) : MeasurableSet {w : E2 | a ≤ w 0 ∧ t ≤ w 1} := by
  have h0 : Measurable (fun w : E2 => w 0) := by fun_prop
  have h1 : Measurable (fun w : E2 => w 1) := by fun_prop
  exact (measurableSet_le measurable_const h0).inter (measurableSet_le measurable_const h1)

theorem measurableSet_quadrant' (a t : ℝ) : MeasurableSet {w : E2 | w 0 ≤ a ∧ w 1 ≤ t} := by
  have h0 : Measurable (fun w : E2 => w 0) := by fun_prop
  have h1 : Measurable (fun w : E2 => w 1) := by fun_prop
  exact (measurableSet_le h0 measurable_const).inter (measurableSet_le h1 measurable_const)

theorem measurableSet_G (q c s a t : ℝ) :
    MeasurableSet {g : Fin 2 → ℝ | a ≤ q * g 0 ∧ t ≤ c * g 0 + s * g 1} := by
  have h0 : Measurable (fun g : Fin 2 → ℝ => q * g 0) := by fun_prop
  have h1 : Measurable (fun g : Fin 2 → ℝ => c * g 0 + s * g 1) := by fun_prop
  exact (measurableSet_le measurable_const h0).inter (measurableSet_le measurable_const h1)

theorem UT_eq (q c s a t : ℝ) :
    UT q c s a t = G2.real {g | a ≤ q * g 0 ∧ t ≤ c * g 0 + s * g 1} := by
  unfold UT
  rw [rep, map_measureReal_apply (measurable_lin q c s) (measurableSet_quadrant a t)]
  congr 1

theorem gaussianReal_scale {v : ℝ} (hv : 0 ≤ v) :
    gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (fun x => √v * x) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hv, Real.coe_toNNReal v hv]

theorem marg (q c s : ℝ) (i : Fin 2) (a : ℝ) :
    HT (multivariateGaussian (0 : E2) (M q c s)) (fun w => w i) a = tail (√(M q c s i i)) a := by
  have hv : 0 ≤ M q c s i i := by
    fin_cases i <;> simp [M] <;> positivity
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : E2)) (M_posSemidef q c s)
    (i := i)
  unfold HT tail
  have hset : {w : E2 | a ≤ w i} = (fun w : E2 => w i) ⁻¹' (Ici a) := rfl
  rw [hset, hmp.measureReal_preimage measurableSet_Ici.nullMeasurableSet]
  have h0 : (0 : E2) i = 0 := rfl
  rw [h0, gaussianReal_scale hv, map_measureReal_apply (measurable_const_mul _) measurableSet_Ici]
  rfl

theorem marg0 (q c s : ℝ) (hq : 0 ≤ q) (a : ℝ) :
    HT (multivariateGaussian (0 : E2) (M q c s)) (fun w => w 0) a = tail q a := by
  rw [marg]
  have : M q c s 0 0 = q ^ 2 := by simp [M]
  rw [this, Real.sqrt_sq hq]

theorem marg1 (q c s : ℝ) (t : ℝ) :
    HT (multivariateGaussian (0 : E2) (M q c s)) (fun w => w 1) t = tail (√(c ^ 2 + s ^ 2)) t := by
  rw [marg]
  have : M q c s 1 1 = c ^ 2 + s ^ 2 := by simp [M]
  rw [this]

/-- Independent coordinates: the joint tail is a product. -/
theorem UT_prod (q s a t : ℝ) : UT q 0 s a t = tail q a * tail s t := by
  rw [UT_eq]
  have hset : {g : Fin 2 → ℝ | a ≤ q * g 0 ∧ t ≤ 0 * g 0 + s * g 1} =
      Set.pi univ (fun i : Fin 2 => if i = 0 then {x : ℝ | a ≤ q * x} else {x | t ≤ s * x}) := by
    ext g
    simp [Set.pi, Fin.forall_fin_two]
  unfold G2 tail Measure.real
  rw [hset, Measure.pi_pi, Fin.prod_univ_two]
  simp [ENNReal.toReal_mul]

/-- Full support: the joint tail is strictly decreasing in its first argument. -/
theorem UT_strict {q s : ℝ} (hq : 0 < q) (hs : 0 < s) (c : ℝ) {a a' : ℝ} (h : a' < a) (t : ℝ) :
    UT q c s a t < UT q c s a' t := by
  rw [UT_eq, UT_eq]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, s * K = |t| + |c| * (|a' / q| + |a / q|) :=
    ⟨(|t| + |c| * (|a' / q| + |a / q|)) / s, by field_simp⟩
  obtain ⟨Bx, hBx⟩ : ∃ Bx : Set (Fin 2 → ℝ), Bx = Set.pi univ
      (fun i : Fin 2 => if i = 0 then Ioo (a' / q) (a / q) else Ioo K (K + 1)) := ⟨_, rfl⟩
  have hBpos : 0 < G2.real Bx := by
    unfold G2 Measure.real
    rw [hBx, Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    exact ENNReal.toReal_pos
      (mul_ne_zero (gauss_Ioo_pos (div_lt_div_of_pos_right h hq)).ne'
        (gauss_Ioo_pos (by linarith)).ne')
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have hmem : ∀ g ∈ Bx, a' < q * g 0 ∧ q * g 0 < a ∧ t ≤ c * g 0 + s * g 1 := by
    intro g hg
    have hg' : (a' / q < g 0 ∧ g 0 < a / q) ∧ (K < g 1 ∧ g 1 < K + 1) := by
      simpa [hBx, Set.pi, Fin.forall_fin_two] using hg
    obtain ⟨⟨h1, h2⟩, h3, _⟩ := hg'
    have e1 : a' < q * g 0 := by
      rw [div_lt_iff₀ hq] at h1
      linarith
    have e2 : q * g 0 < a := by
      rw [lt_div_iff₀ hq] at h2
      linarith
    refine ⟨e1, e2, ?_⟩
    have hg0 : |g 0| ≤ |a' / q| + |a / q| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (a' / q), abs_nonneg (a / q)]
      · linarith [le_abs_self (a / q), abs_nonneg (a' / q)]
    have h4 : s * K < s * g 1 := mul_lt_mul_of_pos_left h3 hs
    have h5 : -(|c| * |g 0|) ≤ c * g 0 := by
      rw [← abs_mul]
      exact neg_abs_le _
    have h6 : |c| * |g 0| ≤ |c| * (|a' / q| + |a / q|) :=
      mul_le_mul_of_nonneg_left hg0 (abs_nonneg c)
    linarith [le_abs_self t]
  have hBm : MeasurableSet Bx := by
    rw [hBx]
    exact MeasurableSet.univ_pi fun i => by split_ifs <;> exact measurableSet_Ioo
  have hdisj : Disjoint {g : Fin 2 → ℝ | a ≤ q * g 0 ∧ t ≤ c * g 0 + s * g 1} Bx :=
    Set.disjoint_left.2 fun g hg hg' => by
      have := hmem g hg'
      linarith [hg.1, this.2.1]
  have hsub : {g : Fin 2 → ℝ | a ≤ q * g 0 ∧ t ≤ c * g 0 + s * g 1} ∪ Bx ⊆
      {g | a' ≤ q * g 0 ∧ t ≤ c * g 0 + s * g 1} := by
    rintro g (hg | hg)
    · exact ⟨h.le.trans hg.1, hg.2⟩
    · exact ⟨(hmem g hg).1.le, (hmem g hg).2.2⟩
  have hmono := measureReal_mono hsub (measure_ne_top G2 _)
  rw [measureReal_union hdisj hBm] at hmono
  linarith

theorem G2_map_neg : G2.map (fun g => -g) = G2 := by
  unfold G2
  have hm : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have : ∀ _ : Fin 2, SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ => -x)) := fun _ => by
    rw [hm]
    infer_instance
  have h := Measure.pi_map_pi (μ := fun _ : Fin 2 => gaussianReal 0 1)
    (f := fun (_ : Fin 2) (x : ℝ) => -x) (fun _ => measurable_neg.aemeasurable)
  simp_rw [hm] at h
  exact h

/-- Symmetry of the centered law: the lower orthant probability is an upper tail. -/
theorem LT_eq (q c s a t : ℝ) :
    (multivariateGaussian (0 : E2) (M q c s)).real {w | w 0 ≤ a ∧ w 1 ≤ t} =
      UT q c s (-a) (-t) := by
  rw [UT_eq, rep, map_measureReal_apply (measurable_lin q c s) (measurableSet_quadrant' a t)]
  have hpre : lin q c s ⁻¹' {w : E2 | w 0 ≤ a ∧ w 1 ≤ t} =
      (fun g : Fin 2 → ℝ => -g) ⁻¹' {g | -a ≤ q * g 0 ∧ -t ≤ c * g 0 + s * g 1} := by
    ext g
    simp only [lin, mem_preimage, mem_ofPred_eq]
    simp
    intro _
    constructor <;> intro h <;> linarith
  rw [hpre, ← map_measureReal_apply measurable_neg (measurableSet_G q c s (-a) (-t)), G2_map_neg]

/-! ### The `Q`-packages of Gaussian tails -/

theorem UT_package {q s : ℝ} (hq : 0 < q) (hs : 0 < s) (c : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    QPackage (UT q c s) μ := by
  have hσ : 0 < √(c ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hX : Measurable (fun w : E2 => w 0) := by fun_prop
  have hY : Measurable (fun w : E2 => w 1) := by fun_prop
  have hH0 : ∀ a, HT (multivariateGaussian (0 : E2) (M q c s)) (fun w => w 0) a =
      Phi (-(a / q)) := fun a => by rw [marg0 q c s hq.le, tail_pos hq]
  have hH1 : ∀ t, HT (multivariateGaussian (0 : E2) (M q c s)) (fun w => w 1) t =
      Phi (-(t / √(c ^ 2 + s ^ 2))) := fun t => by rw [marg1, tail_pos hσ]
  have hUT : UT q c s =
      FT (multivariateGaussian (0 : E2) (M q c s)) (fun w => w 0) (fun w => w 1) := rfl
  have hlipL : ∀ a a' t, |UT q c s a t - UT q c s a' t| ≤ 1 / q * |a - a'| := fun a a' t => by
    rw [hUT]
    refine (FT_abs_left _ _ _ hX a a' t).trans ?_
    rw [hH0, hH0]
    exact PhiS_lip hq a a'
  have hlipR : ∀ a t t', |UT q c s a t - UT q c s a t'| ≤ 1 / √(c ^ 2 + s ^ 2) * |t - t'| :=
    fun a t t' => by
      rw [hUT]
      refine (FT_abs_right _ _ _ hY a t t').trans ?_
      rw [hH1, hH1]
      exact PhiS_lip hσ t t'
  refine QPackage.of_nondeg hμ (fun a t => measureReal_nonneg) (fun a t => measureReal_le_one) ?_
    (1 / q) (by positivity) hlipL (fun a => Phi (-(a / q)))
    (fun t => Phi (-(t / √(c ^ 2 + s ^ 2)))) ?_ ?_ (PhiS_strictAnti hq).antitone
    (PhiS_strictAnti hσ).antitone (PhiS_atTop hq) (PhiS_atTop hσ) ?_ (PhiS_atBot hq)
    (PhiS_atBot hσ) (fun a a' t h => UT_strict hq hs c h t)
  · have hlip : LipschitzWith (1 / q + 1 / √(c ^ 2 + s ^ 2)).toNNReal
        (fun p : ℝ × ℝ => UT q c s p.1 p.2) := by
      refine LipschitzWith.of_dist_le_mul fun p p' => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have h1 := hlipL p.1 p'.1 p.2
      have h2 := hlipR p'.1 p.2 p'.2
      have h3 : |p.1 - p'.1| ≤ dist p p' := by
        rw [Prod.dist_eq, ← Real.dist_eq]
        exact le_max_left _ _
      have h4 : |p.2 - p'.2| ≤ dist p p' := by
        rw [Prod.dist_eq, ← Real.dist_eq]
        exact le_max_right _ _
      have h5 := abs_sub_le (UT q c s p.1 p.2) (UT q c s p'.1 p.2) (UT q c s p'.1 p'.2)
      have h6 : 1 / q * |p.1 - p'.1| ≤ 1 / q * dist p p' :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : 1 / √(c ^ 2 + s ^ 2) * |p.2 - p'.2| ≤ 1 / √(c ^ 2 + s ^ 2) * dist p p' :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      rw [add_mul]
      linarith
    exact hlip.continuous
  · intro a t
    rw [← hH0]
    exact FT_le_left _ _ _ a t
  · intro a t
    rw [← hH1]
    exact FT_le_right _ _ _ a t
  · intro a t
    rw [← hH0, ← hH1]
    exact FT_lower _ _ _ hX hY a t

theorem UT_package_zero {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) :
    QPackage (UT 0 0 s) μ ∧ Qab (UT 0 0 s) μ = fun r => Phi (-(r / (μ * s))) := by
  have hF : ∀ a t, UT 0 0 s a t = (if a ≤ 0 then 1 else 0) * Phi (-(t / s)) := fun a t => by
    rw [UT_prod, tail_zero, tail_pos hs]
  have hμs : 0 < μ * s := by positivity
  refine QPackage.of_explicit (fun a t => measureReal_le_one) _ ?_ ?_ (PhiS_continuous _)
    (PhiS_strictAnti hμs) (PhiS_atBot hμs) (PhiS_atTop hμs)
  · intro a t
    change UT 0 0 s a t ≤ _
    rw [hF]
    split_ifs with h
    · rw [one_mul]
      apply Phi_mono
      have : (a + μ * t) / (μ * s) ≤ t / s := by
        rw [div_le_div_iff₀ hμs hs]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h hs.le]
      linarith
    · rw [zero_mul]
      exact Phi_nonneg _
  · intro r
    have hr : μ * (r / μ) = r := by field_simp
    refine ⟨(0, r / μ), by simpa using hr, ?_⟩
    change UT 0 0 s 0 (r / μ) = _
    rw [hF]
    simp [div_div]

theorem UT_package_one {q μ : ℝ} (hq : 0 < q) (hμ : 0 < μ) :
    QPackage (UT q 0 0) μ ∧ Qab (UT q 0 0) μ = fun r => Phi (-(r / q)) := by
  have hF : ∀ a t, UT q 0 0 a t = Phi (-(a / q)) * (if t ≤ 0 then 1 else 0) := fun a t => by
    rw [UT_prod, tail_zero, tail_pos hq]
  refine QPackage.of_explicit (fun a t => measureReal_le_one) _ ?_ ?_ (PhiS_continuous _)
    (PhiS_strictAnti hq) (PhiS_atBot hq) (PhiS_atTop hq)
  · intro a t
    change UT q 0 0 a t ≤ _
    rw [hF]
    split_ifs with h
    · rw [mul_one]
      apply Phi_mono
      have : (a + μ * t) / q ≤ a / q :=
        div_le_div_of_nonneg_right (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hμ.le h]) hq.le
      linarith
    · rw [mul_zero]
      exact Phi_nonneg _
  · intro r
    refine ⟨(r, 0), by simp, ?_⟩
    change UT q 0 0 r 0 = _
    rw [hF]
    simp

/-! ### Algebra of the dispersion matrix -/

/-- Cauchy–Schwarz step behind the positivity of the determinant of `Σ_α(ρ)`. -/
theorem det_bound (A Bq m2 C E D p ρ : ℝ) (hA : 0 ≤ A) (hBq : 0 ≤ Bq) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hD0 : 0 ≤ D) (hp0 : 0 ≤ p) (hD : D ^ 2 = Bq * E) (hp : p ^ 2 = A * C)
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (A + Bq) * m2 ≤ (A + Bq) * (m2 + C + E) - (ρ ^ 2 * D - ρ * p) ^ 2 := by
  obtain ⟨hρ1, hρ2⟩ := hρ
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
  have hρ4 : ρ ^ 4 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hρ3 : 0 ≤ ρ ^ 3 + 1 := by nlinarith [sq_nonneg ρ, sq_nonneg (ρ - 1)]
  have key1 : 2 * (D * p) ≤ A * E + Bq * C := by
    by_contra hcon
    push Not at hcon
    have h1 : 0 ≤ A * E + Bq * C := add_nonneg (mul_nonneg hA hE) (mul_nonneg hBq hC)
    have h2 : (A * E + Bq * C) ^ 2 < (2 * (D * p)) ^ 2 := pow_lt_pow_left₀ hcon h1 (by norm_num)
    have h3 : (2 * (D * p)) ^ 2 = 4 * (Bq * E) * (A * C) := by
      rw [← hD, ← hp]
      ring
    nlinarith [sq_nonneg (A * E - Bq * C)]
  have e : (A + Bq) * (m2 + C + E) - (ρ ^ 2 * D - ρ * p) ^ 2 - (A + Bq) * m2 =
      A * C * (1 - ρ ^ 2) + Bq * E * (1 - ρ ^ 4) + (A * E + Bq * C - 2 * (D * p)) +
        2 * (ρ ^ 3 + 1) * (D * p) := by
    linear_combination (-ρ ^ 4) * hD + (-ρ ^ 2) * hp
  have t1 : 0 ≤ A * C * (1 - ρ ^ 2) := mul_nonneg (mul_nonneg hA hC) (by linarith)
  have t2 : 0 ≤ Bq * E * (1 - ρ ^ 4) := mul_nonneg (mul_nonneg hBq hE) (by linarith)
  have t4 : 0 ≤ 2 * (ρ ^ 3 + 1) * (D * p) :=
    mul_nonneg (mul_nonneg (by norm_num) hρ3) (mul_nonneg hD0 hp0)
  linarith

/-- Decomposition of the entries of `Σ_α(ρ)` into the variances of the linear and quadratic
parts of the information densities. -/
theorem V_decomp (S₁ S₂ α ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ A Bq m2 C E D p : ℝ, 0 ≤ A ∧ 0 ≤ Bq ∧ 0 ≤ m2 ∧ 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ D ∧ 0 ≤ p ∧
      D ^ 2 = Bq * E ∧ p ^ 2 = A * C ∧ V₁ S₁ α = A + Bq ∧ V₂ S₂ α = m2 + C + E ∧
      V₁₂ S₁ S₂ α ρ = ρ ^ 2 * D - ρ * p ∧ (0 < α → 0 < A) ∧ (α < 1 → 0 < m2) := by
  obtain ⟨h0α, hα1⟩ := hα
  have h1 : 0 ≤ 1 - α := by linarith
  have d1 : 0 < α * S₁ + 1 := by nlinarith [mul_nonneg h0α hS₁.le]
  have d2 : 0 < α * S₂ + 1 := by nlinarith [mul_nonneg h0α hS₂.le]
  have d3 : 0 < S₂ + 1 := by linarith
  have hD0 : 0 ≤ α * S₁ * (1 - α) * S₂ / (2 * (α * S₁ + 1) * (α * S₂ + 1) * (S₂ + 1)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0α hS₁.le) h1) hS₂.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) d1.le) d2.le) d3.le)
  refine ⟨α * S₁ / (α * S₁ + 1) ^ 2, (α * S₁) ^ 2 / (2 * (α * S₁ + 1) ^ 2),
    (1 - α) * S₂ / (S₂ + 1) ^ 2,
    α * (1 - α) ^ 2 * S₂ ^ 3 / ((S₂ + 1) ^ 2 * (α * S₂ + 1) ^ 2),
    (1 - α) ^ 2 * S₂ ^ 2 / (2 * (S₂ + 1) ^ 2 * (α * S₂ + 1) ^ 2),
    α * S₁ * (1 - α) * S₂ / (2 * (α * S₁ + 1) * (α * S₂ + 1) * (S₂ + 1)),
    2 * √(S₂ / S₁) * (α * S₁ * (1 - α) * S₂ / (2 * (α * S₁ + 1) * (α * S₂ + 1) * (S₂ + 1))),
    ?_, ?_, ?_, ?_, ?_, hD0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg h0α hS₁.le) (sq_nonneg _)
  · positivity
  · exact div_nonneg (mul_nonneg h1 hS₂.le) (sq_nonneg _)
  · exact div_nonneg (mul_nonneg (mul_nonneg h0α (sq_nonneg _)) (pow_nonneg hS₂.le 3))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · positivity
  · exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hD0
  · field_simp
  · rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hS₂.le hS₁.le)]
    field_simp
  · unfold V₁ dispersion
    field_simp
    ring
  · unfold V₂ dispersion crossDispersion
    field_simp
    ring
  · have I3 : crossDispersion (α * S₁) (α * S₂) - crossDispersion (α * S₁) S₂ =
        α * S₁ * (1 - α) * S₂ / (2 * (α * S₁ + 1) * (α * S₂ + 1) * (S₂ + 1)) := by
      unfold crossDispersion
      field_simp
      ring
    unfold V₁₂
    rw [I3]
    ring
  · intro hα0
    exact div_pos (mul_pos hα0 hS₁) (pow_pos d1 2)
  · intro hα1'
    exact div_pos (mul_pos (by linarith) hS₂) (pow_pos d3 2)

theorem V₁_nonneg (S₁ α : ℝ) (hS₁ : 0 < S₁) (hα : 0 ≤ α) : 0 ≤ V₁ S₁ α := by
  unfold V₁ dispersion
  have : 0 ≤ α * S₁ := mul_nonneg hα hS₁.le
  positivity

theorem V₁_pos (S₁ α : ℝ) (hS₁ : 0 < S₁) (hα : 0 < α) : 0 < V₁ S₁ α := by
  unfold V₁ dispersion
  have : 0 < α * S₁ := mul_pos hα hS₁
  positivity

theorem det_nonneg (S₁ S₂ α ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hα : α ∈ Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ V₂ S₂ α ∧ V₁₂ S₁ S₂ α ρ ^ 2 ≤ V₁ S₁ α * V₂ S₂ α ∧
      (α ∈ Ioo (0 : ℝ) 1 → V₁₂ S₁ S₂ α ρ ^ 2 < V₁ S₁ α * V₂ S₂ α) := by
  obtain ⟨A, Bq, m2, C, E, D, p, hA, hBq, hm2, hC, hE, hD0, hp0, hD, hp, e1, e2, e12, hApos,
    hmpos⟩ := V_decomp S₁ S₂ α ρ hS₁ hS₂ hα
  have hb := det_bound A Bq m2 C E D p ρ hA hBq hC hE hD0 hp0 hD hp hρ
  rw [e1, e2, e12]
  refine ⟨by linarith, ?_, fun hI => ?_⟩
  · have : 0 ≤ (A + Bq) * m2 := mul_nonneg (add_nonneg hA hBq) hm2
    linarith
  · have : 0 < (A + Bq) * m2 := mul_pos (add_pos_of_pos_of_nonneg (hApos hI.1) hBq) (hmpos hI.2)
    linarith

theorem mu_pos (S₁ S₂ α : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hα : 0 ≤ α) : 0 < mu S₁ S₂ α := by
  unfold mu GaussianBCSecondOrder.condVar
  exact div_pos (add_pos_of_nonneg_of_pos hα (by positivity))
    (add_pos_of_nonneg_of_pos hα (by positivity))

theorem mu_identity (S₁ S₂ α : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hα : 0 ≤ α) :
    mu S₁ S₂ α * (S₂ / (2 * (1 + α * S₂))) = S₁ / (2 * (1 + α * S₁)) := by
  have d1 : (1 + α * S₁) ≠ 0 := by nlinarith [mul_nonneg hα hS₁.le]
  have d2 : (1 + α * S₂) ≠ 0 := by nlinarith [mul_nonneg hα hS₂.le]
  have h1 : α + 1 / S₁ = (1 + α * S₁) / S₁ := by
    field_simp
    ring
  have h2 : α + 1 / S₂ = (1 + α * S₂) / S₂ := by
    field_simp
    ring
  unfold mu GaussianBCSecondOrder.condVar
  rw [h1, h2]
  field_simp

/-! ### Matching `Σ_α(ρ)` with the representation -/

theorem dispM_eq {S₁ S₂ α ρ q c s : ℝ} (h1 : V₁ S₁ α = q ^ 2) (h2 : V₁₂ S₁ S₂ α ρ = c * q)
    (h3 : V₂ S₂ α = c ^ 2 + s ^ 2) : dispersionMatrix S₁ S₂ α ρ = M q c s := by
  unfold dispersionMatrix M
  rw [h1, h2, h3]

theorem M_posDef {q s : ℝ} (hq : 0 < q) (hs : 0 < s) (c : ℝ) : (M q c s).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (M_posSemidef q c s).1 fun x hx => ?_
  simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 => hx (by
      ext i
      fin_cases i <;> simp [h0, h1])
    have : 0 < (q * x 0) ^ 2 := by positivity
    rw [h1]
    nlinarith
  · have : 0 < (s * x 1) ^ 2 := by positivity
    nlinarith [sq_nonneg (q * x 0 + c * x 1)]

theorem dispM_zero (S₁ S₂ ρ : ℝ) (hS₂ : 0 < S₂) :
    dispersionMatrix S₁ S₂ 0 ρ = M 0 0 (√(V₂ S₂ 0)) ∧ 0 < √(V₂ S₂ 0) := by
  have hV : V₂ S₂ 0 = dispersion S₂ := by
    simp [V₂, dispersion, crossDispersion]
  have hpos : 0 < V₂ S₂ 0 := by
    rw [hV]
    unfold dispersion
    positivity
  refine ⟨dispM_eq ?_ ?_ ?_, Real.sqrt_pos.2 hpos⟩
  · simp [V₁, dispersion]
  · simp [V₁₂, crossDispersion]
  · rw [Real.sq_sqrt hpos.le]
    ring

theorem dispM_one (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) :
    dispersionMatrix S₁ S₂ 1 ρ = M (√(V₁ S₁ 1)) 0 0 ∧ 0 < √(V₁ S₁ 1) := by
  have hpos : 0 < V₁ S₁ 1 := V₁_pos S₁ 1 hS₁ one_pos
  refine ⟨dispM_eq ?_ ?_ ?_, Real.sqrt_pos.2 hpos⟩
  · rw [Real.sq_sqrt hpos.le]
  · simp [V₁₂]
  · unfold V₂ dispersion crossDispersion
    field_simp
    ring

theorem interior_rep (S₁ S₂ α ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ∃ q c s : ℝ, 0 < q ∧ 0 < s ∧ dispersionMatrix S₁ S₂ α ρ = M q c s ∧
      (ρ = 0 → c = 0 ∧ q = √(V₁ S₁ α) ∧ s = √(V₂ S₂ α)) := by
  have hV₁ : 0 < V₁ S₁ α := V₁_pos S₁ α hS₁ hα.1
  obtain ⟨_, _, hdet⟩ := det_nonneg S₁ S₂ α ρ hS₁ hS₂ ⟨hα.1.le, hα.2.le⟩ hρ
  have hdet' := hdet hα
  have hq : 0 < √(V₁ S₁ α) := Real.sqrt_pos.2 hV₁
  have hc2 : (V₁₂ S₁ S₂ α ρ / √(V₁ S₁ α)) ^ 2 = V₁₂ S₁ S₂ α ρ ^ 2 / V₁ S₁ α := by
    rw [div_pow, Real.sq_sqrt hV₁.le]
  have hpos : 0 < V₂ S₂ α - (V₁₂ S₁ S₂ α ρ / √(V₁ S₁ α)) ^ 2 := by
    rw [hc2, sub_pos, div_lt_iff₀ hV₁]
    linarith
  refine ⟨√(V₁ S₁ α), V₁₂ S₁ S₂ α ρ / √(V₁ S₁ α),
    √(V₂ S₂ α - (V₁₂ S₁ S₂ α ρ / √(V₁ S₁ α)) ^ 2), hq, Real.sqrt_pos.2 hpos,
    dispM_eq ?_ ?_ ?_, fun h0 => ?_⟩
  · rw [Real.sq_sqrt hV₁.le]
  · rw [div_mul_cancel₀ _ hq.ne']
  · rw [Real.sq_sqrt hpos.le]
    ring
  · have hz : V₁₂ S₁ S₂ α ρ = 0 := by
      rw [h0]
      simp [V₁₂]
    refine ⟨by rw [hz, zero_div], rfl, ?_⟩
    rw [hz]
    simp

/-! ### Transfer to the functions of the paper -/

section transfer

variable {S₁ S₂ α ρ q c s : ℝ}

theorem upperTail_eq (hM : dispersionMatrix S₁ S₂ α ρ = M q c s) :
    upperTail S₁ S₂ α ρ = UT q c s := by
  funext a t
  unfold upperTail dispersionLaw UT
  rw [hM]

theorem Qfun_eq (hM : dispersionMatrix S₁ S₂ α ρ = M q c s) :
    Qfun S₁ S₂ α ρ = Qab (UT q c s) (mu S₁ S₂ α) := by
  funext r
  unfold Qfun Qab
  rw [upperTail_eq hM]

theorem Gfun_eq (hM : dispersionMatrix S₁ S₂ α ρ = M q c s) :
    Gfun S₁ S₂ α ρ = fun ε => Function.invFun (Qab (UT q c s) (mu S₁ S₂ α)) (1 - ε) := by
  funext ε
  unfold Gfun
  rw [Qfun_eq hM]

theorem Psi_eq (hM : dispersionMatrix S₁ S₂ α ρ = M q c s) (a t : ℝ) :
    Psi S₁ S₂ α ρ a t = UT q c s (-a) (-t) := by
  unfold Psi dispersionLaw
  rw [hM]
  exact LT_eq q c s a t

theorem core (hM : dispersionMatrix S₁ S₂ α ρ = M q c s)
    (P : QPackage (UT q c s) (mu S₁ S₂ α)) :
    (dispersionMatrix S₁ S₂ α ρ).PosSemidef ∧
    (∀ r : ℝ, ∃ z : ℝ × ℝ, z.1 + mu S₁ S₂ α * z.2 = r ∧
      upperTail S₁ S₂ α ρ z.1 z.2 = Qfun S₁ S₂ α ρ r) ∧
    Continuous (Qfun S₁ S₂ α ρ) ∧
    StrictAnti (Qfun S₁ S₂ α ρ) ∧
    Tendsto (Qfun S₁ S₂ α ρ) atBot (𝓝 1) ∧
    Tendsto (Qfun S₁ S₂ α ρ) atTop (𝓝 0) ∧
    ContinuousOn (Gfun S₁ S₂ α ρ) (Set.Ioo (0 : ℝ) 1) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsGreatest
        ((fun z : ℝ × ℝ => z.1 + mu S₁ S₂ α * z.2) ''
          {z | 1 - ε ≤ upperTail S₁ S₂ α ρ z.1 z.2})
        (Gfun S₁ S₂ α ρ ε)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact M_posSemidef q c s
  · rw [upperTail_eq hM, Qfun_eq hM]
    exact P.attained
  · rw [Qfun_eq hM]
    exact P.cont
  · rw [Qfun_eq hM]
    exact P.anti
  · rw [Qfun_eq hM]
    exact P.lim_bot
  · rw [Qfun_eq hM]
    exact P.lim_top
  · rw [Gfun_eq hM]
    exact P.continuousOn_inv
  · intro ε hε
    rw [upperTail_eq hM, Gfun_eq hM]
    exact P.isGreatest hε

end transfer

end GC

end GaussianBCSecondOrder

open GaussianBCSecondOrder GaussianBCSecondOrder.GC

theorem solution (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁)
    (α ρ : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (dispersionMatrix S₁ S₂ α ρ).PosSemidef ∧
    (α ∈ Set.Ioo (0 : ℝ) 1 → (dispersionMatrix S₁ S₂ α ρ).PosDef) ∧
    (∀ r : ℝ, ∃ z : ℝ × ℝ, z.1 + mu S₁ S₂ α * z.2 = r ∧
      upperTail S₁ S₂ α ρ z.1 z.2 = Qfun S₁ S₂ α ρ r) ∧
    Continuous (Qfun S₁ S₂ α ρ) ∧
    StrictAnti (Qfun S₁ S₂ α ρ) ∧
    Tendsto (Qfun S₁ S₂ α ρ) atBot (𝓝 1) ∧
    Tendsto (Qfun S₁ S₂ α ρ) atTop (𝓝 0) ∧
    ContinuousOn (Gfun S₁ S₂ α ρ) (Set.Ioo (0 : ℝ) 1) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsGreatest
        ((fun z : ℝ × ℝ => z.1 + mu S₁ S₂ α * z.2) ''
          {z | 1 - ε ≤ upperTail S₁ S₂ α ρ z.1 z.2})
        (Gfun S₁ S₂ α ρ ε)) ∧
    (∀ r : ℝ, Qfun S₁ S₂ 0 ρ r = Phi (-(r / (mu S₁ S₂ 0 * Real.sqrt (V₂ S₂ 0))))) ∧
    (∀ r : ℝ, Qfun S₁ S₂ 1 ρ r = Phi (-(r / Real.sqrt (V₁ S₁ 1)))) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Gfun S₁ S₂ 0 ρ ε = mu S₁ S₂ 0 * Real.sqrt (V₂ S₂ 0) * PhiInv ε) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, Gfun S₁ S₂ 1 ρ ε = Real.sqrt (V₁ S₁ 1) * PhiInv ε) ∧
    (α ∈ Set.Ioo (0 : ℝ) 1 → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      {L : ℝ × ℝ | L.1 + mu S₁ S₂ α * L.2 ≤ Gfun S₁ S₂ α ρ ε} =
        ⋃ β : ℝ, {L : ℝ × ℝ | 1 - ε ≤
          Psi S₁ S₂ α ρ (β * S₁ / (2 * (1 + α * S₁)) - L.1)
            (-(β * S₂ / (2 * (1 + α * S₂))) - L.2)}) ∧
    (α ∈ Set.Ioo (0 : ℝ) 1 → ρ = 0 → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      IsGreatest
        ((fun e : ℝ × ℝ =>
            Real.sqrt (V₁ S₁ α) * PhiInv e.1 + mu S₁ S₂ α * Real.sqrt (V₂ S₂ α) * PhiInv e.2) ''
          {e | e.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ e.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
            1 - ε ≤ (1 - e.1) * (1 - e.2)})
        (Gfun S₁ S₂ α 0 ε)) := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  obtain ⟨hM0, hs0⟩ := dispM_zero S₁ S₂ ρ hS₂
  obtain ⟨hM1, hq1⟩ := dispM_one S₁ S₂ ρ hS₁ hS₂
  have hμ0 := mu_pos S₁ S₂ 0 hS₁ hS₂ le_rfl
  have hμ1 := mu_pos S₁ S₂ 1 hS₁ hS₂ zero_le_one
  obtain ⟨P0, hQ0⟩ := UT_package_zero hs0 hμ0
  obtain ⟨P1, hQ1⟩ := UT_package_one hq1 hμ1
  have c10 : ∀ r : ℝ, Qfun S₁ S₂ 0 ρ r = Phi (-(r / (mu S₁ S₂ 0 * Real.sqrt (V₂ S₂ 0)))) :=
    fun r => by rw [Qfun_eq hM0, hQ0]
  have c11 : ∀ r : ℝ, Qfun S₁ S₂ 1 ρ r = Phi (-(r / Real.sqrt (V₁ S₁ 1))) :=
    fun r => by rw [Qfun_eq hM1, hQ1]
  have c12 : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Gfun S₁ S₂ 0 ρ ε = mu S₁ S₂ 0 * Real.sqrt (V₂ S₂ 0) * PhiInv ε := by
    intro ε hε
    have hq : Qab (UT 0 0 (Real.sqrt (V₂ S₂ 0))) (mu S₁ S₂ 0)
        (mu S₁ S₂ 0 * Real.sqrt (V₂ S₂ 0) * PhiInv ε) = 1 - ε := by
      rw [hQ0]
      change Phi (-(mu S₁ S₂ 0 * Real.sqrt (V₂ S₂ 0) * PhiInv ε /
        (mu S₁ S₂ 0 * Real.sqrt (V₂ S₂ 0)))) = 1 - ε
      rw [mul_div_cancel_left₀ _ (mul_pos hμ0 hs0).ne', Phi_neg, Phi_PhiInv hε]
    rw [Gfun_eq hM0]
    exact P0.inv_eq hq
  have c13 : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Gfun S₁ S₂ 1 ρ ε = Real.sqrt (V₁ S₁ 1) * PhiInv ε := by
    intro ε hε
    have hq : Qab (UT (Real.sqrt (V₁ S₁ 1)) 0 0) (mu S₁ S₂ 1)
        (Real.sqrt (V₁ S₁ 1) * PhiInv ε) = 1 - ε := by
      rw [hQ1]
      change Phi (-(Real.sqrt (V₁ S₁ 1) * PhiInv ε / Real.sqrt (V₁ S₁ 1))) = 1 - ε
      rw [mul_div_cancel_left₀ _ hq1.ne', Phi_neg, Phi_PhiInv hε]
    rw [Gfun_eq hM1]
    exact P1.inv_eq hq
  have hex : ∃ q c s : ℝ, dispersionMatrix S₁ S₂ α ρ = M q c s ∧
      QPackage (UT q c s) (mu S₁ S₂ α) := by
    rcases eq_or_lt_of_le hα.1 with h0 | h0
    · rw [← h0]
      exact ⟨_, _, _, hM0, P0⟩
    · rcases eq_or_lt_of_le hα.2 with h1 | h1
      · rw [h1]
        exact ⟨_, _, _, hM1, P1⟩
      · obtain ⟨q, c, s, hq, hs, hM, _⟩ := interior_rep S₁ S₂ α ρ hS₁ hS₂ ⟨h0, h1⟩ hρ
        exact ⟨q, c, s, hM, UT_package hq hs c (mu_pos S₁ S₂ α hS₁ hS₂ h0.le)⟩
  obtain ⟨q', c', s', hM', P'⟩ := hex
  have hcore := core hM' P'
  obtain ⟨hpsd, h3, h4, h5, h6, h7, h8, h9⟩ := hcore
  refine ⟨hpsd, ?_, h3, h4, h5, h6, h7, h8, h9, c10, c11, c12, c13, ?_, ?_⟩
  · intro hI
    obtain ⟨q, c, s, hq, hs, hM, _⟩ := interior_rep S₁ S₂ α ρ hS₁ hS₂ hI hρ
    rw [hM]
    exact M_posDef hq hs c
  · intro hI ε hε
    obtain ⟨q, c, s, hq, hs, hM, _⟩ := interior_rep S₁ S₂ α ρ hS₁ hS₂ hI hρ
    have P := UT_package hq hs c (mu_pos S₁ S₂ α hS₁ hS₂ hI.1.le)
    have hid := mu_identity S₁ S₂ α hS₁ hS₂ hI.1.le
    have d2 : (1 + α * S₂) ≠ 0 := by nlinarith [mul_nonneg hI.1.le hS₂.le]
    have hS₂' : S₂ ≠ 0 := hS₂.ne'
    rw [Gfun_eq hM]
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [P.mem_halfspace_iff hε]
    simp_rw [Psi_eq hM]
    constructor
    · rintro ⟨z, hz, hF⟩
      refine ⟨(z.2 - L.2) * (2 * (1 + α * S₂)) / S₂, ?_⟩
      have e2 : -(-((z.2 - L.2) * (2 * (1 + α * S₂)) / S₂ * S₂ / (2 * (1 + α * S₂))) - L.2) =
          z.2 := by
        field_simp
        ring
      have e0 : (z.2 - L.2) * (2 * (1 + α * S₂)) / S₂ * S₁ / (2 * (1 + α * S₁)) =
          mu S₁ S₂ α * (z.2 - L.2) := by
        rw [mul_div_assoc, ← hid]
        field_simp
      have e1 : -((z.2 - L.2) * (2 * (1 + α * S₂)) / S₂ * S₁ / (2 * (1 + α * S₁)) - L.1) =
          z.1 := by
        rw [e0]
        linarith
      rw [e1, e2]
      exact hF
    · rintro ⟨β, hβ⟩
      refine ⟨(-(β * S₁ / (2 * (1 + α * S₁)) - L.1), -(-(β * S₂ / (2 * (1 + α * S₂))) - L.2)),
        ?_, hβ⟩
      have e0 : mu S₁ S₂ α * (β * S₂ / (2 * (1 + α * S₂))) = β * S₁ / (2 * (1 + α * S₁)) := by
        rw [mul_div_assoc β, mul_left_comm, hid, mul_div_assoc]
      have e1 : mu S₁ S₂ α * -(-(β * S₂ / (2 * (1 + α * S₂))) - L.2) =
          mu S₁ S₂ α * (β * S₂ / (2 * (1 + α * S₂))) + mu S₁ S₂ α * L.2 := by ring
      change -(β * S₁ / (2 * (1 + α * S₁)) - L.1) +
        mu S₁ S₂ α * -(-(β * S₂ / (2 * (1 + α * S₂))) - L.2) = L.1 + mu S₁ S₂ α * L.2
      rw [e1, e0]
      ring
  · intro hI hρ0 ε hε
    subst hρ0
    obtain ⟨q, c, s, hq, hs, hM, hz⟩ := interior_rep S₁ S₂ α 0 hS₁ hS₂ hI hρ
    obtain ⟨hc, hqe, hse⟩ := hz rfl
    subst hc
    have P := UT_package hq hs 0 (mu_pos S₁ S₂ α hS₁ hS₂ hI.1.le)
    have hUT : ∀ a t, UT q 0 s a t = (1 - Phi (a / q)) * (1 - Phi (t / s)) := fun a t => by
      rw [UT_prod, tail_pos hq, tail_pos hs, Phi_neg, Phi_neg]
    rw [Gfun_eq hM, ← hqe, ← hse]
    obtain ⟨⟨z, hz1, hz2⟩, hub⟩ := P.isGreatest hε
    constructor
    · refine ⟨(Phi (z.1 / q), Phi (z.2 / s)),
        ⟨⟨Phi_pos _, Phi_lt_one _⟩, ⟨Phi_pos _, Phi_lt_one _⟩, ?_⟩, ?_⟩
      · change 1 - ε ≤ (1 - Phi (z.1 / q)) * (1 - Phi (z.2 / s))
        rw [← hUT]
        exact hz1
      · change q * PhiInv (Phi (z.1 / q)) + mu S₁ S₂ α * s * PhiInv (Phi (z.2 / s)) = _
        rw [PhiInv_Phi, PhiInv_Phi]
        refine Eq.trans ?_ hz2
        change _ = z.1 + mu S₁ S₂ α * z.2
        field_simp
    · rintro _ ⟨e, ⟨he1, he2, he3⟩, rfl⟩
      have hmem : 1 - ε ≤ UT q 0 s (q * PhiInv e.1) (s * PhiInv e.2) := by
        rw [hUT, mul_div_cancel_left₀ _ hq.ne', mul_div_cancel_left₀ _ hs.ne', Phi_PhiInv he1,
          Phi_PhiInv he2]
        exact he3
      have := hub ⟨(q * PhiInv e.1, s * PhiInv e.2), hmem, rfl⟩
      change q * PhiInv e.1 + mu S₁ S₂ α * s * PhiInv e.2 ≤ _
      have e' : q * PhiInv e.1 + mu S₁ S₂ α * s * PhiInv e.2 =
          q * PhiInv e.1 + mu S₁ S₂ α * (s * PhiInv e.2) := by ring
      rw [e']
      exact this
