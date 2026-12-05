-- Prove2me | solution 1 for RoughSurfaceScattering.Pimp_far_field_profile
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T05:42:41.693639+00:00
-- url     : https://prove2.me/submissions/a509fb78-f38f-421f-8fb1-290fad99eda3

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set

namespace PPF
universe u

theorem cd_int : ∀ (n : ℕ) {E G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (μ : Measure ℝ) (F : E × ℝ → G) (U : Set E), IsOpen U → ContDiffOn ℝ n F (U ×ˢ univ) →
    ∀ b : ℝ → ℝ, Integrable b μ →
    (∀ j ≤ n, ∀ x ∈ U, ∀ t, ‖iteratedFDeriv ℝ j (fun y => F (y, t)) x‖ ≤ b t) →
    ContDiffOn ℝ n (fun x => ∫ t, F (x, t) ∂μ) U := by
  intro n
  induction n with
  | zero =>
    intro E G _ _ _ _ _ μ F U hU hF b hb hbd
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    have hc : ContinuousOn F (U ×ˢ univ) := hF.continuousOn
    apply continuousOn_of_dominated (bound := b)
    · intro x hx
      exact (hc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun t => ⟨hx, trivial⟩)).aestronglyMeasurable
    · intro x hx
      exact ae_of_all _ fun t => by simpa using hbd 0 le_rfl x hx t
    · exact hb
    · exact ae_of_all _ fun t => hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun y hy => ⟨hy, trivial⟩)
  | succ n ih =>
    intro E G _ _ _ _ _ μ F U hU hF b hb hbd
    have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
    have hFd : ∀ x ∈ U, ∀ t, DifferentiableAt ℝ F (x, t) := fun x hx t =>
      (hF.differentiableOn (by simp)).differentiableAt (hO.mem_nhds ⟨hx, trivial⟩)
    set F' : E × ℝ → (E →L[ℝ] G) := fun p => fderiv ℝ (fun y => F (y, p.2)) p.1 with hF'
    have hdiff : ∀ x ∈ U, ∀ t, HasFDerivAt (fun y => F (y, t)) (F' (x, t)) x := fun x hx t =>
      ((hFd x hx t).comp x (differentiableAt_id.prodMk (differentiableAt_const t))).hasFDerivAt
    have hF'eq : ∀ p ∈ U ×ˢ (univ : Set ℝ),
        F' p = (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
      rintro ⟨x, t⟩ ⟨hx, -⟩
      exact ((hFd x hx t).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)).fderiv
    have hF'cd : ContDiffOn ℝ n F' (U ×ˢ univ) :=
      ((hF.fderiv_of_isOpen hO (by push_cast; rfl)).clm_comp contDiffOn_const).congr hF'eq
    have hbd' : ∀ j ≤ n, ∀ x ∈ U, ∀ t, ‖iteratedFDeriv ℝ j (fun y => F' (y, t)) x‖ ≤ b t := by
      intro j hj x hx t
      simp only [hF']
      rw [norm_iteratedFDeriv_fderiv]
      exact hbd (j + 1) (by omega) x hx t
    have hmeas : ∀ x ∈ U, AEStronglyMeasurable (fun t => F (x, t)) μ := fun x hx =>
      (hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun t => ⟨hx, trivial⟩)).aestronglyMeasurable
    have hmeas' : ∀ x ∈ U, AEStronglyMeasurable (fun t => F' (x, t)) μ := fun x hx =>
      (hF'cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun t => ⟨hx, trivial⟩)).aestronglyMeasurable
    have hderiv : ∀ x ∈ U,
        HasFDerivAt (fun x => ∫ t, F (x, t) ∂μ) (∫ t, F' (x, t) ∂μ) x := by
      intro x hx
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := U) (bound := b)
        (F := fun y t => F (y, t)) (F' := fun y t => F' (y, t))
        (hU.mem_nhds hx) ?_ ?_ (hmeas' x hx) ?_ hb ?_
      · filter_upwards [hU.mem_nhds hx] with y hy using hmeas y hy
      · exact hb.mono' (hmeas x hx)
          (ae_of_all _ fun t => by simpa using hbd 0 (by omega) x hx t)
      · refine ae_of_all _ fun t y hy => ?_
        have := hbd 1 (by omega) y hy t
        rwa [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero] at this
      · exact ae_of_all _ fun t y hy => hdiff y hy t
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    exact (ih μ F' U hU hF'cd b hb hbd').congr (fun x hx => (hderiv x hx).fderiv)

end PPF


open Filter Topology Set

namespace PPF

lemma cpow_iter (c : ℂ) (n : ℕ) : ∀ ζ ∈ Complex.slitPlane,
    iteratedDeriv n (fun w : ℂ => w ^ c) ζ = (∏ j ∈ Finset.range n, (c - j)) * ζ ^ (c - n) := by
  induction n with
  | zero => intro ζ _; simp
  | succ n ih =>
    intro ζ hζ
    have hev : iteratedDeriv n (fun w : ℂ => w ^ c) =ᶠ[𝓝 ζ]
        fun w => (∏ j ∈ Finset.range n, (c - j)) * w ^ (c - n) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hζ] with w hw using ih w hw
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((Complex.hasStrictDerivAt_cpow_const (c := c - n) hζ).hasDerivAt.const_mul _).deriv,
      Finset.prod_range_succ]
    push_cast
    ring_nf

def T : Set ℂ := {ζ | ζ.im < -1 / 4}

lemma T_open : IsOpen T := isOpen_lt Complex.continuous_im continuous_const

lemma T_slit {ζ : ℂ} (h : ζ ∈ T) : ζ ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (by have : ζ.im < -1 / 4 := h; linarith [this] <;> exact ne_of_lt (by linarith)))

lemma cpow_cd {c : ℂ} {ζ : ℂ} (h : ζ ∈ Complex.slitPlane) : ContDiffAt ℂ ⊤ (fun w : ℂ => w ^ c) ζ :=
  (analyticAt_id.cpow analyticAt_const h).contDiffAt

lemma cpow_bd {r : ℝ} (hr : r ≤ 0) (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ T) :
    ‖iteratedFDerivWithin ℝ n (fun w : ℂ => w ^ (r : ℂ)) T ζ‖ ≤
      (∏ j ∈ Finset.range n, ‖(r : ℂ) - j‖) * (1 / 4 : ℝ) ^ (r - n) := by
  rw [iteratedFDerivWithin_of_isOpen n T_open hζ,
    ← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜' := ℂ) ((cpow_cd (T_slit hζ)).of_le le_top),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, cpow_iter _ _ _ (T_slit hζ), norm_mul, norm_prod,
    show (r : ℂ) - n = ((r - n : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  · have : (1 / 4 : ℝ) < ‖ζ‖ := by
      have h1 : ζ.im < -1 / 4 := hζ
      have h2 := Complex.abs_im_le_norm ζ
      rw [abs_of_neg (by linarith)] at h2; linarith
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) this.le (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)

end PPF


open MeasureTheory Filter Topology Set

namespace PPF

lemma aff_bd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g0 g1 : ℝ × ℝ → G}
    (h0 : ContDiff ℝ 5 g0) (h1 : ContDiff ℝ 5 g1) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ C ≥ (1 : ℝ), ∀ x ∈ K, ∀ s : ℝ, ∀ i ≤ 5,
      ‖iteratedFDeriv ℝ i (fun y => g0 y + s • g1 y) x‖ ≤ C * (1 + |s|) := by
  have hc : Continuous (fun x => ∑ i ∈ Finset.range 6,
      (‖iteratedFDeriv ℝ i g0 x‖ + ‖iteratedFDeriv ℝ i g1 x‖)) := by
    refine continuous_finset_sum _ (fun i hi => ?_)
    have hi' : (i : WithTop ℕ∞) ≤ 5 := by
      have := Finset.mem_range.mp hi; exact_mod_cast (by omega : i ≤ 5)
    exact ((h0.continuous_iteratedFDeriv hi').norm).add ((h1.continuous_iteratedFDeriv hi').norm)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, le_max_right _ _, fun x hx s i hi => ?_⟩
  have hsum := hB x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))] at hsum
  have hle : ‖iteratedFDeriv ℝ i g0 x‖ + ‖iteratedFDeriv ℝ i g1 x‖ ≤ B :=
    (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g0 x‖ + ‖iteratedFDeriv ℝ i g1 x‖)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))).trans hsum
  have hi' : (i : WithTop ℕ∞) ≤ 5 := by exact_mod_cast hi
  have e : (fun y => g0 y + s • g1 y) = g0 + s • g1 := rfl
  rw [e, iteratedFDeriv_add_apply (h0.of_le hi').contDiffAt (((h1.of_le hi').const_smul s).contDiffAt (f := s • g1)),
    iteratedFDeriv_const_smul_apply ((h1.of_le hi').contDiffAt)]
  calc _ ≤ ‖iteratedFDeriv ℝ i g0 x‖ + |s| * ‖iteratedFDeriv ℝ i g1 x‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
    _ ≤ B + |s| * B := by
        have := norm_nonneg (iteratedFDeriv ℝ i g0 x)
        have := norm_nonneg (iteratedFDeriv ℝ i g1 x)
        gcongr <;> linarith
    _ ≤ max B 1 + |s| * max B 1 := by gcongr <;> exact le_max_left _ _
    _ = max B 1 * (1 + |s|) := by ring

lemma mul_bd {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ 5 f U)
    (hg : ContDiffOn ℝ 5 g U) {x : ℝ × ℝ} (hx : x ∈ U) {A B : ℝ}
    (hA : ∀ i ≤ 5, ‖iteratedFDerivWithin ℝ i f U x‖ ≤ A)
    (hB : ∀ i ≤ 5, ‖iteratedFDerivWithin ℝ i g U x‖ ≤ B) :
    ∀ n ≤ 5, ‖iteratedFDerivWithin ℝ n (fun y => f y * g y) U x‖ ≤ 32 * A * B := by
  intro n hn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num))
  refine (norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (by exact_mod_cast hn)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        gcongr
        · exact hA i (by omega)
        · exact hB (n - i) (by omega)
    _ = (2 : ℝ) ^ n * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 32 * A * B := by
        have : (2 : ℝ) ^ n ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hn
        have : (0 : ℝ) ≤ A * B := mul_nonneg hA0 hB0
        nlinarith

lemma comp_bd {r : ℝ} (hr : r ≤ 0) {g0 g1 : ℝ × ℝ → ℂ} (h0 : ContDiff ℝ 5 g0)
    (h1 : ContDiff ℝ 5 g1) {U K : Set (ℝ × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    (hT : ∀ s : ℝ, MapsTo (fun y => g0 y + s • g1 y) U T) :
    ∃ C, ∀ x ∈ U, ∀ s : ℝ, ∀ i ≤ 5,
      ‖iteratedFDerivWithin ℝ i (fun y => (g0 y + s • g1 y) ^ (r : ℂ)) U x‖ ≤ C * (1 + |s|) ^ 5 := by
  obtain ⟨Ca, hCa1, hCa⟩ := aff_bd h0 h1 hK
  set Cg := ∑ i ∈ Finset.range 6, (∏ j ∈ Finset.range i, ‖(r : ℂ) - j‖) * (1 / 4 : ℝ) ^ (r - i)
    with hCg
  have hgcd : ContDiffOn ℝ 5 (fun w : ℂ => w ^ (r : ℂ)) T := fun w hw =>
    (((cpow_cd (c := (r : ℂ)) (T_slit hw)).restrict_scalars ℝ).of_le le_top).contDiffWithinAt
  refine ⟨120 * Cg * Ca ^ 5, fun x hx s i hi => ?_⟩
  set D := Ca * (1 + |s|) with hD
  have hD1 : 1 ≤ D := by
    have : 1 ≤ 1 + |s| := by have := abs_nonneg s; linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Ca * (1 + |s|) := by gcongr
  have hfcd : ContDiffOn ℝ 5 (fun y => g0 y + s • g1 y) U := (h0.add (h1.const_smul s)).contDiffOn
  have hb := norm_iteratedFDerivWithin_comp_le (n := i) (C := Cg) (D := D) hgcd hfcd
    (by exact_mod_cast hi) T_open.uniqueDiffOn hU.uniqueDiffOn (hT s) hx
    (fun l hl => by
      refine (cpow_bd hr l (hT s hx)).trans ?_
      exact Finset.single_le_sum
        (f := fun i => (∏ j ∈ Finset.range i, ‖(r : ℂ) - j‖) * (1 / 4 : ℝ) ^ (r - i))
        (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity))
        (Finset.mem_range.mpr (by omega)))
    (fun l hl1 hl2 => by
      rw [iteratedFDerivWithin_of_isOpen l hU hx]
      refine (hCa x (hUK hx) s l (by omega)).trans ?_
      exact le_self_pow₀ hD1 (by omega))
  refine hb.trans ?_
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg
    (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity))
  have hf : (i.factorial : ℝ) ≤ 120 := by
    have : i.factorial ≤ (5).factorial := Nat.factorial_le hi
    exact_mod_cast this
  have hDp : D ^ i ≤ D ^ 5 := pow_le_pow_right₀ hD1 hi
  calc (i.factorial : ℝ) * Cg * D ^ i ≤ 120 * Cg * D ^ 5 := by gcongr
    _ = 120 * Cg * Ca ^ 5 * (1 + |s|) ^ 5 := by rw [hD]; ring

end PPF


open MeasureTheory Filter Topology Set

namespace PPF

noncomputable def Ar (M : ℝ) : ℝ := |M| + 2
noncomputable def ηr (M : ℝ) : ℝ := 1 / (4 * Ar M)
def Ur (M : ℝ) : Set (ℝ × ℝ) := Ioo (-ηr M) (ηr M) ×ˢ Ioo (-Ar M) (Ar M)
def Kr (M : ℝ) : Set (ℝ × ℝ) := Icc (-ηr M) (ηr M) ×ˢ Icc (-Ar M) (Ar M)

lemma Ar_pos (M : ℝ) : 0 < Ar M := by unfold Ar; positivity
lemma ηr_pos (M : ℝ) : 0 < ηr M := by have := Ar_pos M; unfold ηr; positivity
lemma Ur_open (M : ℝ) : IsOpen (Ur M) := isOpen_Ioo.prod isOpen_Ioo
lemma Kr_cpt (M : ℝ) : IsCompact (Kr M) := isCompact_Icc.prod isCompact_Icc
lemma Ur_sub (M : ℝ) : Ur M ⊆ Kr M := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
lemma Ur_prod {M : ℝ} {x : ℝ × ℝ} (hx : x ∈ Ur M) : |x.1 * x.2| < 1 / 4 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
  have hA := Ar_pos M
  have e : ηr M * Ar M = 1 / 4 := by unfold ηr; field_simp
  rw [abs_mul]
  have a1 : |x.1| < ηr M := abs_lt.mpr ⟨h1, h2⟩
  have a2 : |x.2| < Ar M := abs_lt.mpr ⟨h3, h4⟩
  calc |x.1| * |x.2| ≤ |x.1| * Ar M := by gcongr
    _ < ηr M * Ar M := by gcongr
    _ = 1 / 4 := e

noncomputable def g0a (x : ℝ × ℝ) : ℂ := 1 + ((x.1 * x.2 : ℝ) : ℂ)
noncomputable def g1a (x : ℝ × ℝ) : ℂ := Complex.I * ((x.1 * x.2 * x.1 : ℝ) : ℂ)
noncomputable def g0b (_x : ℝ × ℝ) : ℂ := -2 * Complex.I
noncomputable def g1b (x : ℝ × ℝ) : ℂ := ((x.1 : ℝ) : ℂ)
noncomputable def g0c (x : ℝ × ℝ) : ℂ := -Complex.I * (1 + ((x.1 * x.2 : ℝ) : ℂ))

lemma ofR {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 5 f) : ContDiff ℝ 5 (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf
lemma g0a_cd : ContDiff ℝ 5 g0a := contDiff_const.add (ofR (by fun_prop))
lemma g1a_cd : ContDiff ℝ 5 g1a := contDiff_const.mul (ofR (by fun_prop))
lemma g0b_cd : ContDiff ℝ 5 g0b := contDiff_const
lemma g1b_cd : ContDiff ℝ 5 g1b := ofR (by fun_prop)
lemma g0c_cd : ContDiff ℝ 5 g0c := contDiff_const.mul (contDiff_const.add (ofR (by fun_prop)))

lemma mapsT_b (s : ℝ) : MapsTo (fun y => g0b y + s • g1b y) univ T := by
  intro y _
  show (g0b y + s • g1b y).im < -1 / 4
  simp [g0b, g1b]; norm_num

lemma mapsT_c (M s : ℝ) : MapsTo (fun y => g0c y + s • g1b y) (Ur M) T := by
  intro y hy
  show (g0c y + s • g1b y).im < -1 / 4
  have := (abs_lt.mp (Ur_prod hy)).1
  simp [g0c, g1b]; linarith

noncomputable def Fi (k : ℝ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  ((2 * Real.exp (-k * p.2 ^ 2) : ℝ) : ℂ) *
    ((g0a p.1 + (p.2 ^ 2) • g1a p.1) * (g0b p.1 + (p.2 ^ 2) • g1b p.1) ^ ((-(1 / 2) : ℝ) : ℂ) *
      (g0c p.1 + (p.2 ^ 2) • g1b p.1) ^ ((-2 : ℝ) : ℂ))

lemma cpT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ} {x : E} {r : ℝ}
    (hf : ContDiffAt ℝ 5 f x) (hT : f x ∈ T) : ContDiffAt ℝ 5 (fun y => f y ^ (r : ℂ)) x :=
  ((((cpow_cd (c := (r : ℂ)) (T_slit hT)).restrict_scalars ℝ).of_le le_top).comp x hf)

lemma Fi_cd (k M : ℝ) : ContDiffOn ℝ 5 (Fi k) (Ur M ×ˢ univ) := by
  rintro ⟨x, t⟩ ⟨hx, -⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hb : g0b x + (t ^ 2) • g1b x ∈ T := mapsT_b (t ^ 2) (mem_univ x)
  have hc : g0c x + (t ^ 2) • g1b x ∈ T := mapsT_c M (t ^ 2) hx
  have ca : ContDiff ℝ 5 (fun p : (ℝ × ℝ) × ℝ => g0a p.1 + (p.2 ^ 2) • g1a p.1) :=
    (g0a_cd.comp contDiff_fst).add ((contDiff_snd.pow 2).smul (g1a_cd.comp contDiff_fst))
  have cb : ContDiff ℝ 5 (fun p : (ℝ × ℝ) × ℝ => g0b p.1 + (p.2 ^ 2) • g1b p.1) :=
    (g0b_cd.comp contDiff_fst).add ((contDiff_snd.pow 2).smul (g1b_cd.comp contDiff_fst))
  have cc : ContDiff ℝ 5 (fun p : (ℝ × ℝ) × ℝ => g0c p.1 + (p.2 ^ 2) • g1b p.1) :=
    (g0c_cd.comp contDiff_fst).add ((contDiff_snd.pow 2).smul (g1b_cd.comp contDiff_fst))
  have ce : ContDiff ℝ 5 (fun p : (ℝ × ℝ) × ℝ => ((2 * Real.exp (-k * p.2 ^ 2) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_snd.pow 2))))
  unfold Fi
  exact ce.contDiffAt.mul ((ca.contDiffAt.mul (cpT cb.contDiffAt hb)).mul (cpT cc.contDiffAt hc))

lemma bint (k : ℝ) (hk : 0 < k) :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ 11 * Real.exp (-k * u ^ 2)) := by
  have h : ∀ j : ℕ, Integrable (fun u : ℝ => u ^ (2 * j) * Real.exp (-k * u ^ 2)) := by
    intro j
    have := integrable_rpow_mul_exp_neg_mul_sq hk (s := ((2 * j : ℕ) : ℝ))
      (by have : (0:ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    refine this.congr (ae_of_all _ fun u => ?_)
    simp only [Real.rpow_natCast]
  have e : (fun u : ℝ => (1 + u ^ 2) ^ 11 * Real.exp (-k * u ^ 2)) =
      fun u => ∑ j ∈ Finset.range 12,
        ((Nat.choose 11 j : ℝ) * (u ^ (2 * j) * Real.exp (-k * u ^ 2))) := by
    ext u
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, ← pow_mul]; ring
  rw [e]
  exact integrable_finsetSum _ (fun j _ => (h j).const_mul _)

lemma Fi_bd (k M : ℝ) : ∃ Kc ≥ (0 : ℝ), ∀ j ≤ 5, ∀ x ∈ Ur M, ∀ t : ℝ,
    ‖iteratedFDeriv ℝ j (fun y => Fi k (y, t)) x‖ ≤
      Kc * ((1 + t ^ 2) ^ 11 * Real.exp (-k * t ^ 2)) := by
  obtain ⟨C1, hC1, h1⟩ := aff_bd g0a_cd g1a_cd (Kr_cpt M)
  obtain ⟨C2, h2⟩ := comp_bd (r := -(1 / 2)) (by norm_num) g0b_cd g1b_cd (Ur_open M) (Kr_cpt M)
    (Ur_sub M) (fun s => (mapsT_b s).mono_left (subset_univ _))
  obtain ⟨C3, h3⟩ := comp_bd (r := -2) (by norm_num) g0c_cd g1b_cd (Ur_open M) (Kr_cpt M)
    (Ur_sub M) (mapsT_c M)
  set C2' := max C2 0
  set C3' := max C3 0
  have hC2 : 0 ≤ C2' := le_max_right _ _
  have hC3 : 0 ≤ C3' := le_max_right _ _
  refine ⟨2 * 1024 * C1 * C2' * C3', by positivity, fun j hj x hx t => ?_⟩
  set s := t ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg t
  have has : |s| = s := abs_of_nonneg hs0
  have hU := Ur_open M
  set f1 := fun y => g0a y + s • g1a y with hf1
  set f2 := fun y => (g0b y + s • g1b y) ^ ((-(1 / 2) : ℝ) : ℂ) with hf2
  set f3 := fun y => (g0c y + s • g1b y) ^ ((-2 : ℝ) : ℂ) with hf3
  have c1 : ContDiffOn ℝ 5 f1 (Ur M) := (g0a_cd.add (g1a_cd.const_smul s)).contDiffOn
  have c2 : ContDiffOn ℝ 5 f2 (Ur M) := fun y _ =>
    (cpT ((g0b_cd.add (g1b_cd.const_smul s)).contDiffAt) (mapsT_b s (mem_univ y))).contDiffWithinAt
  have c3 : ContDiffOn ℝ 5 f3 (Ur M) := fun y hy =>
    (cpT ((g0c_cd.add (g1b_cd.const_smul s)).contDiffAt) (mapsT_c M s hy)).contDiffWithinAt
  have hA : ∀ i ≤ 5, ‖iteratedFDerivWithin ℝ i f1 (Ur M) x‖ ≤ C1 * (1 + s) := fun i hi => by
    rw [iteratedFDerivWithin_of_isOpen i hU hx, ← has]; exact h1 x (Ur_sub M hx) s i hi
  have hB : ∀ i ≤ 5, ‖iteratedFDerivWithin ℝ i f2 (Ur M) x‖ ≤ C2' * (1 + s) ^ 5 := fun i hi => by
    refine (h2 x hx s i hi).trans ?_; rw [has]; gcongr; exact le_max_left _ _
  have hC : ∀ i ≤ 5, ‖iteratedFDerivWithin ℝ i f3 (Ur M) x‖ ≤ C3' * (1 + s) ^ 5 := fun i hi => by
    refine (h3 x hx s i hi).trans ?_; rw [has]; gcongr; exact le_max_left _ _
  have m12 := mul_bd hU c1 c2 hx hA hB
  have m123 := mul_bd hU (c1.mul c2) c3 hx m12 hC j hj
  set c : ℂ := ((2 * Real.exp (-k * t ^ 2) : ℝ) : ℂ) with hc
  have hsl : (fun y => Fi k (y, t)) = c • (fun y => f1 y * f2 y * f3 y) := by
    ext y; simp [Fi, hc, hf1, hf2, hf3, hs]
  have hcd : ContDiffAt ℝ j (fun y => f1 y * f2 y * f3 y) x :=
    (((c1.mul c2).mul c3).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hj)
  rw [hsl, iteratedFDeriv_const_smul_apply hcd, norm_smul,
    ← iteratedFDerivWithin_of_isOpen j hU hx]
  have hcn : ‖c‖ = 2 * Real.exp (-k * t ^ 2) := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hcn]
  have he : 0 < Real.exp (-k * t ^ 2) := Real.exp_pos _
  calc 2 * Real.exp (-k * t ^ 2) * ‖iteratedFDerivWithin ℝ j (fun y => f1 y * f2 y * f3 y) (Ur M) x‖
      ≤ 2 * Real.exp (-k * t ^ 2) * (32 * (32 * (C1 * (1 + s)) * (C2' * (1 + s) ^ 5)) *
          (C3' * (1 + s) ^ 5)) := by gcongr
    _ = 2 * 1024 * C1 * C2' * C3' * ((1 + t ^ 2) ^ 11 * Real.exp (-k * t ^ 2)) := by
        rw [hs]; ring

lemma I_cd (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ContDiffOn ℝ 5 (fun x => ∫ t in Ioi (0 : ℝ), Fi k (x, t)) (Ur M) := by
  obtain ⟨Kc, -, hK⟩ := Fi_bd k M
  exact cd_int 5 (volume.restrict (Ioi 0)) (Fi k) (Ur M) (Ur_open M) (Fi_cd k M)
    (fun t => Kc * ((1 + t ^ 2) ^ 11 * Real.exp (-k * t ^ 2)))
    (((bint k hk).const_mul Kc).restrict) (fun j hj x hx t => hK j hj x hx t)

end PPF


open MeasureTheory Filter Topology Set

namespace PPF

noncomputable def G (k r a t : ℝ) : ℂ :=
  ((t ^ (-(1 / 2 : ℝ)) * Real.exp (-k * r * t) : ℝ) : ℂ) *
    ((r : ℂ) + ((1 : ℝ) : ℂ) * (a : ℂ) * (1 + Complex.I * t)) /
    ((((t : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ)) *
      ((r : ℂ) * t - Complex.I * (r + ((1 : ℝ) : ℂ) * a)) ^ 2)

lemma pt_id (k q a u : ℝ) (hq : 0 < q) (hu : 0 < u) (hra : 0 < q ^ 2 + a) :
    (2 * u) • G k (q ^ 2) a ((q ^ 2)⁻¹ * u ^ 2) = ((q⁻¹ : ℝ) : ℂ) * Fi k (((q ^ 2)⁻¹, a), u) := by
  unfold G Fi g0a g1a g0b g1b g0c
  simp only []
  set t := (q ^ 2)⁻¹ * u ^ 2 with ht
  have htr : t ^ (-(1 / 2 : ℝ)) = q * u⁻¹ := by
    rw [show t = (u / q) ^ 2 by rw [ht]; field_simp, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one, inv_div, div_eq_mul_inv]
  have he : Real.exp (-k * q ^ 2 * t) = Real.exp (-k * u ^ 2) := by
    congr 1; rw [ht]; field_simp
  set Φ2 : ℂ := -2 * Complex.I + (u ^ 2) • (((q ^ 2)⁻¹ : ℝ) : ℂ) with hΦ2
  set Φ3 : ℂ := -Complex.I * (1 + (((q ^ 2)⁻¹ * a : ℝ) : ℂ)) + (u ^ 2) • (((q ^ 2)⁻¹ : ℝ) : ℂ)
    with hΦ3
  have hB2 : (t : ℂ) - 2 * Complex.I = Φ2 := by
    rw [hΦ2, ht, Complex.real_smul]; push_cast; ring
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hB3 : ((q ^ 2 : ℝ) : ℂ) * t - Complex.I * ((q ^ 2 : ℝ) + ((1 : ℝ) : ℂ) * a) =
      ((q ^ 2 : ℝ) : ℂ) * Φ3 := by
    rw [hΦ3, ht, Complex.real_smul]; push_cast; field_simp; ring
  have e3 : Φ3 = ((u ^ 2 * (q ^ 2)⁻¹ : ℝ) : ℂ) + ((-(1 + (q ^ 2)⁻¹ * a) : ℝ) : ℂ) * Complex.I := by
    rw [hΦ3, Complex.real_smul]; push_cast; ring
  have e2 : Φ2 = ((u ^ 2 * (q ^ 2)⁻¹ : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I := by
    rw [hΦ2, Complex.real_smul]; push_cast; ring
  have hΦ3ne : Φ3 ≠ 0 := by
    intro h
    rw [e3] at h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.zero_im, mul_zero, mul_one, zero_add] at this
    have : 0 < 1 + (q ^ 2)⁻¹ * a := by
      have : (q ^ 2)⁻¹ * (q ^ 2 + a) = 1 + (q ^ 2)⁻¹ * a := by field_simp
      rw [← this]; positivity
    linarith
  have hP : Φ2 ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro ⟨h, _⟩
    rw [e2] at h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.zero_im, mul_zero, mul_one, zero_add] at this
    norm_num at this
  rw [hB2, hB3, htr, he,
    show ((-(1 / 2) : ℝ) : ℂ) = -(1 / 2 : ℂ) by push_cast; ring, Complex.cpow_neg,
    show ((-2 : ℝ) : ℂ) = -(2 : ℂ) by push_cast; ring, Complex.cpow_neg, Complex.cpow_two,
    Complex.real_smul]
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  simp only [Complex.real_smul, ht]
  push_cast
  field_simp
  ring

lemma int_id (k q a : ℝ) (hq : 0 < q) (hra : 0 < q ^ 2 + a) :
    ∫ t in Ioi (0 : ℝ), G k (q ^ 2) a t =
      (((q ^ 2)⁻¹ * q⁻¹ : ℝ) : ℂ) * ∫ u in Ioi (0 : ℝ), Fi k (((q ^ 2)⁻¹, a), u) := by
  have h1 := integral_comp_mul_left_Ioi (G k (q ^ 2) a) 0 (b := (q ^ 2)⁻¹) (by positivity)
  rw [mul_zero, inv_inv] at h1
  have h2 := integral_comp_rpow_Ioi (fun x => G k (q ^ 2) a ((q ^ 2)⁻¹ * x)) (p := 2) (by norm_num)
  have h3 : ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
      G k (q ^ 2) a ((q ^ 2)⁻¹ * x ^ (2 : ℝ)) =
      ∫ x in Ioi (0 : ℝ), ((q⁻¹ : ℝ) : ℂ) * Fi k (((q ^ 2)⁻¹, a), x) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu : 0 < u := hu
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, abs_two,
      show u ^ (2 : ℝ) = u ^ 2 by exact_mod_cast Real.rpow_natCast u 2]
    exact pt_id k q a u hq hu hra
  have hG : ∫ t in Ioi (0 : ℝ), G k (q ^ 2) a t =
      (q ^ 2)⁻¹ • ∫ x in Ioi (0 : ℝ), G k (q ^ 2) a ((q ^ 2)⁻¹ * x) := by
    rw [h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hG, ← h2, h3, integral_const_mul, Complex.real_smul]
  push_cast; ring

lemma pimp_id (k : ℝ) (z : RoughSurfaceScattering.R2) (hz : 0 < ‖z‖) (hra : 0 < ‖z‖ + z 1) :
    RoughSurfaceScattering.Pimp k 1 z = Complex.exp (Complex.I * k * ‖z‖) *
      ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / Real.pi * ∫ u in Ioi (0 : ℝ), Fi k ((‖z‖⁻¹, z 1), u) := by
  have e : RoughSurfaceScattering.Pimp k 1 z =
      ((‖z‖ : ℂ) * Complex.exp (Complex.I * k * ‖z‖) / Real.pi) *
        ∫ t in Ioi (0 : ℝ), G k ‖z‖ (z 1) t := rfl
  set q := Real.sqrt ‖z‖ with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hz
  have hzq : ‖z‖ = q ^ 2 := (Real.sq_sqrt hz.le).symm
  have hr : ‖z‖ ^ (-(1 / 2 : ℝ)) = q⁻¹ := by
    rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow]
  rw [e, hr, hzq, int_id k q (z 1) hq0 (by rw [← hzq]; exact hra)]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  push_cast
  field_simp

end PPF


open MeasureTheory Filter Topology Set

namespace PPF

lemma sq_m2i : (-2 * Complex.I) ^ (1 / 2 : ℂ) = 1 - Complex.I := by
  have hne : (-2 * Complex.I) ≠ 0 := by simp
  have hn : ‖-2 * Complex.I‖ = 2 := by simp
  have ha : Complex.arg (-2 * Complex.I) = -(Real.pi / 2) := by
    rw [show -2 * Complex.I = ((2 : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      Complex.arg_real_mul _ (by norm_num), Complex.arg_neg_I]
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log, hn, ha]
  have e : ((Real.log 2 : ℝ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) * (1 / 2 : ℂ) =
      ((Real.log 2 / 2 : ℝ) : ℂ) + ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [h2]
  have hs : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (1 / 2 - Complex.I / 2) * hs

lemma I0 (k : ℝ) (hk : 0 < k) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), Fi k (((0 : ℝ), a), u) =
      -(Real.pi : ℂ) * ((1 + Complex.I) / (2 * Real.sqrt (Real.pi * k))) := by
  have hF : ∀ u : ℝ, Fi k (((0 : ℝ), a), u) =
      -((1 + Complex.I) / 2) * ((2 * Real.exp (-k * u ^ 2) : ℝ) : ℂ) := by
    intro u
    unfold Fi g0a g1a g0b g1b g0c
    simp only [zero_mul, mul_zero, Complex.ofReal_zero, add_zero, smul_zero]
    rw [show ((-(1 / 2) : ℝ) : ℂ) = -(1 / 2 : ℂ) by push_cast; ring, Complex.cpow_neg, sq_m2i,
      show ((-2 : ℝ) : ℂ) = -(2 : ℂ) by push_cast; ring, Complex.cpow_neg, Complex.cpow_two]
    have : (1 - Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    field_simp
    ring_nf
    have h4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    rw [Complex.I_sq, h4]; ring
  simp_rw [hF]
  rw [integral_const_mul, integral_complex_ofReal, integral_const_mul, integral_gaussian_Ioi]
  have hπ : 0 < Real.pi := Real.pi_pos
  have e1 : Real.sqrt (Real.pi / k) = Real.sqrt Real.pi / Real.sqrt k :=
    Real.sqrt_div' _ hk.le
  have e2 : Real.sqrt (Real.pi * k) = Real.sqrt Real.pi * Real.sqrt k :=
    Real.sqrt_mul hπ.le _
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hπ
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hpp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hπ.le
  rw [e1, e2]
  have hsp' : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
  have hsk' : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast hsk.ne'
  have hppc : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hπ.le]
  push_cast
  field_simp
  rw [← hppc]

noncomputable def χ2 : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
noncomputable def σf (τ : ℝ) : ℝ := τ * χ2 τ
lemma σf_cd : ContDiff ℝ 4 σf := contDiff_id.mul χ2.contDiff
lemma σf_le (τ : ℝ) : |σf τ| ≤ 2 := by
  unfold σf
  by_cases ht : |τ| < 2
  · rw [abs_mul, abs_of_nonneg χ2.nonneg]
    calc |τ| * χ2 τ ≤ |τ| * 1 := by gcongr; exact χ2.le_one
      _ ≤ 2 := by linarith
  · rw [χ2.zero_of_le_dist (by
      show (2 : ℝ) ≤ dist τ 0
      rw [Real.dist_eq, sub_zero]; linarith)]
    norm_num
lemma σf_eq {τ : ℝ} (ht : |τ| ≤ 1) : σf τ = τ := by
  unfold σf
  rw [χ2.one_of_mem_closedBall (by
    show τ ∈ Metric.closedBall (0 : ℝ) 1
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht), mul_one]

def U2 (M : ℝ) : Set (ℝ × ℝ) := Ioo (-(ηr M / 4)) (ηr M / 4) ×ˢ Ioo (-(Ar M / 2)) (Ar M / 2)
def K2 (M : ℝ) : Set (ℝ × ℝ) := Icc (-(ηr M / 2)) (ηr M / 2) ×ˢ Icc (-(Ar M / 2)) (Ar M / 2)
lemma U2_open (M : ℝ) : IsOpen (U2 M) := isOpen_Ioo.prod isOpen_Ioo
lemma K2_cpt (M : ℝ) : IsCompact (K2 M) := isCompact_Icc.prod isCompact_Icc
lemma K2_sub (M : ℝ) : K2 M ⊆ Ur M := by
  have h1 := ηr_pos M; have h2 := Ar_pos M
  refine prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
    (Icc_subset_Ioo (by linarith) (by linarith))
lemma maps2 {M : ℝ} {x : ℝ × ℝ} (hx : x ∈ U2 M) {s : ℝ} (hs : |s| ≤ 2) :
    (s * x.1, x.2) ∈ K2 M := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
  have hη := ηr_pos M
  have ha : |x.1| ≤ ηr M / 4 := abs_le.mpr ⟨h1.le, h2.le⟩
  have hb : |s * x.1| ≤ ηr M / 2 := by
    rw [abs_mul]
    calc |s| * |x.1| ≤ 2 * (ηr M / 4) := by gcongr
      _ = ηr M / 2 := by ring
  exact ⟨abs_le.mp hb, ⟨h3.le, h4.le⟩⟩

noncomputable def Iint (k : ℝ) (x : ℝ × ℝ) : ℂ := ∫ u in Ioi (0 : ℝ), Fi k (x, u)
noncomputable def DI (k : ℝ) (y : ℝ × ℝ) : ℂ := fderiv ℝ (Iint k) y (1, 0)

lemma DI_cd {k : ℝ} (hk : 0 < k) (M : ℝ) : ContDiffOn ℝ 4 (DI k) (Ur M) :=
  ((I_cd k hk M).fderiv_of_isOpen (Ur_open M) (by norm_num)).clm_apply contDiffOn_const

noncomputable def Lm (s : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
lemma Lm_apply (s : ℝ) (y : ℝ × ℝ) : Lm s y = (s * y.1, y.2) := by simp [Lm]
lemma Lm_norm {s : ℝ} (hs : |s| ≤ 2) : ‖Lm s‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  simp only [Lm_apply, Prod.norm_def, Real.norm_eq_abs, abs_mul]
  refine max_le ?_ ?_
  · calc |s| * |y.1| ≤ 2 * |y.1| := by gcongr
      _ ≤ 2 * max |y.1| |y.2| := by gcongr; exact le_max_left _ _
  · calc |y.2| ≤ max |y.1| |y.2| := le_max_right _ _
      _ ≤ 2 * max |y.1| |y.2| := by
          have : 0 ≤ max |y.1| |y.2| := (abs_nonneg y.1).trans (le_max_left _ _)
          linarith

noncomputable def Hh (k : ℝ) (p : (ℝ × ℝ) × ℝ) : ℂ := DI k (σf p.2 * p.1.1, p.1.2)

lemma Hh_cd {k : ℝ} (hk : 0 < k) (M : ℝ) : ContDiffOn ℝ 4 (Hh k) (U2 M ×ˢ univ) := by
  have hm : ContDiff ℝ 4 (fun p : (ℝ × ℝ) × ℝ => (σf p.2 * p.1.1, p.1.2)) :=
    ((σf_cd.comp contDiff_snd).mul contDiff_fst.fst).prodMk contDiff_fst.snd
  exact (DI_cd hk M).comp hm.contDiffOn
    (fun p hp => K2_sub M (maps2 hp.1 (σf_le p.2)))

lemma Hh_bd {k : ℝ} (hk : 0 < k) (M : ℝ) : ∃ B, ∀ j ≤ 4, ∀ x ∈ U2 M, ∀ τ : ℝ,
    ‖iteratedFDeriv ℝ j (fun y => Hh k (y, τ)) x‖ ≤ B := by
  have hc : ContinuousOn (fun y => ∑ i ∈ Finset.range 5,
      ‖iteratedFDerivWithin ℝ i (DI k) (Ur M) y‖) (K2 M) := by
    refine continuousOn_finsetSum _ (fun i hi => ?_)
    have hi' : (i : WithTop ℕ∞) ≤ 4 := by
      have := Finset.mem_range.mp hi; exact_mod_cast (by omega : i ≤ 4)
    exact (((DI_cd hk M).continuousOn_iteratedFDerivWithin hi'
      (Ur_open M).uniqueDiffOn).mono (K2_sub M)).norm
  obtain ⟨B0, hB0⟩ := (K2_cpt M).exists_bound_of_continuousOn hc
  refine ⟨max B0 0 * 16, fun j hj x hx τ => ?_⟩
  set s := σf τ
  have hs : |s| ≤ 2 := σf_le τ
  have he : (fun y => Hh k (y, τ)) = DI k ∘ Lm s := by
    ext y; simp [Hh, Lm_apply, s]
  have hLx : Lm s x ∈ Ur M := by rw [Lm_apply]; exact K2_sub M (maps2 hx hs)
  have hpre : IsOpen (Lm s ⁻¹' Ur M) := (Ur_open M).preimage (Lm s).continuous
  rw [he, ← iteratedFDerivWithin_of_isOpen j hpre hLx,
    ContinuousLinearMap.iteratedFDerivWithin_comp_right (Lm s) (DI_cd hk M)
      (Ur_open M).uniqueDiffOn hpre.uniqueDiffOn hLx (by exact_mod_cast hj)]
  have hb1 : ‖iteratedFDerivWithin ℝ j (DI k) (Ur M) (Lm s x)‖ ≤ max B0 0 := by
    have hsum := hB0 (Lm s x) (by rw [Lm_apply]; exact maps2 hx hs)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] at hsum
    refine le_trans ?_ (le_max_of_le_left hsum)
    exact Finset.single_le_sum
      (f := fun i => ‖iteratedFDerivWithin ℝ i (DI k) (Ur M) (Lm s x)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  calc _ ≤ ‖iteratedFDerivWithin ℝ j (DI k) (Ur M) (Lm s x)‖ * ∏ _i : Fin j, ‖Lm s‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ max B0 0 * 2 ^ j := by
        gcongr
        calc ∏ _i : Fin j, ‖Lm s‖ ≤ ∏ _i : Fin j, (2 : ℝ) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => Lm_norm hs)
          _ = 2 ^ j := by simp
    _ ≤ max B0 0 * 16 := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        calc (2 : ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
          _ = 16 := by norm_num

noncomputable def Kf (k : ℝ) (x : ℝ × ℝ) : ℂ := ∫ τ in Ioc (0 : ℝ) 1, Hh k (x, τ)

lemma K_cd {k : ℝ} (hk : 0 < k) (M : ℝ) : ContDiffOn ℝ 4 (Kf k) (U2 M) := by
  obtain ⟨B, hB⟩ := Hh_bd hk M
  exact cd_int 4 (volume.restrict (Ioc 0 1)) (Hh k) (U2 M) (U2_open M) (Hh_cd hk M)
    (fun _ => B) (integrable_const B) (fun j hj x hx τ => hB j hj x hx τ)

lemma hadamard {k : ℝ} (hk : 0 < k) {M : ℝ} {x : ℝ × ℝ} (hx : x ∈ U2 M) :
    Iint k x = Iint k (0, x.2) + (x.1 : ℂ) * Kf k x := by
  obtain ⟨ε, a⟩ := x
  have hγ : ∀ τ ∈ uIcc (0 : ℝ) 1, (τ * ε, a) ∈ Ur M := fun τ hτ => by
    have : |τ| ≤ 1 := by
      rw [uIcc_of_le zero_le_one] at hτ; rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    exact K2_sub M (maps2 hx (by linarith))
  have hId : ∀ y ∈ Ur M, HasFDerivAt (Iint k) (fderiv ℝ (Iint k) y) y := fun y hy =>
    (((I_cd k hk M).differentiableOn (by norm_num)).differentiableAt
      ((Ur_open M).mem_nhds hy)).hasFDerivAt
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ => Iint k (τ * ε, a)) ((ε : ℂ) * DI k (τ * ε, a)) τ := by
    intro τ hτ
    have hp : HasDerivAt (fun τ : ℝ => (τ * ε, a)) ((ε, 0) : ℝ × ℝ) τ := by
      have := ((hasDerivAt_id τ).mul_const ε).prodMk (hasDerivAt_const τ a)
      simpa using this
    have h2 := (hId _ (hγ τ hτ)).comp_hasDerivAt τ hp
    have e : fderiv ℝ (Iint k) (τ * ε, a) ((ε, 0) : ℝ × ℝ) = (ε : ℂ) * DI k (τ * ε, a) := by
      rw [show ((ε, 0) : ℝ × ℝ) = ε • ((1 : ℝ), (0 : ℝ)) by simp, map_smul, Complex.real_smul]
      rfl
    rw [e] at h2
    exact h2
  have hcont : ContinuousOn (fun τ : ℝ => (ε : ℂ) * DI k (τ * ε, a)) (uIcc 0 1) :=
    continuousOn_const.mul ((DI_cd hk M).continuousOn.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const).continuousOn hγ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [one_mul, zero_mul] at hftc
  have hK : Kf k (ε, a) = ∫ τ in (0 : ℝ)..1, DI k (τ * ε, a) := by
    rw [intervalIntegral.integral_of_le zero_le_one, Kf]
    refine setIntegral_congr_fun measurableSet_Ioc (fun τ hτ => ?_)
    have : |τ| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    simp [Hh, σf_eq this]
  rw [hK, ← intervalIntegral.integral_const_mul, hftc]
  ring

lemma expand {k : ℝ} (hk : 0 < k) {M : ℝ} {x : ℝ × ℝ} (hx : x ∈ U2 M) :
    Iint k x = -(Real.pi : ℂ) * ((1 + Complex.I) / (2 * Real.sqrt (Real.pi * k))) +
      (x.1 : ℂ) * Kf k x := by
  rw [hadamard hk hx, Iint, I0 k hk]

end PPF


open MeasureTheory Filter Topology Set

namespace PPF

noncomputable def ρf (p : ℝ × ℝ) : ℝ := Real.sqrt (1 + p.2 ^ 2 * p.1 ^ 2)
lemma ρf_pos (p : ℝ × ℝ) : 0 < ρf p := Real.sqrt_pos.mpr (by positivity)
lemma ρf_ge (p : ℝ × ℝ) : 1 ≤ ρf p := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (p.2 * p.1)])
lemma ρf_cd : ContDiff ℝ 4 ρf :=
  (contDiff_const.add ((contDiff_snd.pow 2).mul (contDiff_fst.pow 2))).sqrt
    (fun p => by positivity)

noncomputable def Vin (k : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * k * ((p.2 ^ 2 * p.1 / (1 + ρf p) : ℝ) : ℂ)) *
    (((ρf p) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Kf k (p.1 / ρf p, p.2) / Real.pi

lemma Vin_cd {k : ℝ} (hk : 0 < k) (M : ℝ) : ContDiffOn ℝ 4 (Vin k) (U2 M) := by
  have hm : ContDiff ℝ 4 (fun p : ℝ × ℝ => (p.1 / ρf p, p.2)) :=
    (contDiff_fst.div ρf_cd (fun p => (ρf_pos p).ne')).prodMk contDiff_snd
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 / ρf p, p.2)) (U2 M) (U2 M) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    refine ⟨?_, h3⟩
    have hab : |p.1 / ρf p| ≤ |p.1| := by
      rw [abs_div, abs_of_pos (ρf_pos p)]
      exact div_le_self (abs_nonneg _) (ρf_ge p)
    have : |p.1| < ηr M / 4 := abs_lt.mpr ⟨h1, h2⟩
    exact abs_lt.mp (hab.trans_lt this)
  have hK := (K_cd hk M).comp hm.contDiffOn hmaps
  have he : ContDiff ℝ 4 (fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * k * ((p.2 ^ 2 * p.1 / (1 + ρf p) : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (((contDiff_snd.pow 2).mul contDiff_fst).div (contDiff_const.add ρf_cd)
        (fun p => by have := ρf_pos p; linarith))))
  have hr : ContDiff ℝ 4 (fun p : ℝ × ℝ => (((ρf p) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ρf_cd.rpow_const_of_ne (fun p => (ρf_pos p).ne'))
  exact ((he.contDiffOn.mul hr.contDiffOn).mul hK).div_const _

noncomputable def Mp (M : ℝ) : ℝ := 2 * |M| + 4

lemma Ar_Mp (M : ℝ) : Ar (Mp M) / 2 = |M| + 3 := by
  unfold Ar Mp; rw [abs_of_nonneg (by positivity)]; ring

noncomputable def χe (M : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨ηr (Mp M) / 16, ηr (Mp M) / 8, by have := ηr_pos (Mp M); positivity,
    by have := ηr_pos (Mp M); linarith⟩
noncomputable def χa (M : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨|M| + 1, |M| + 2, by positivity, by linarith⟩

noncomputable def Vg (k M : ℝ) (p : ℝ × ℝ) : ℂ := ((χe M p.1 * χa M p.2 : ℝ) : ℂ) * Vin k p

lemma Vg_cd {k : ℝ} (hk : 0 < k) (M : ℝ) : ContDiff ℝ 4 (Vg k M) := by
  have hχ : ContDiff ℝ 4 (fun p : ℝ × ℝ => ((χe M p.1 * χa M p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (((χe M).contDiff.comp contDiff_fst).mul
      ((χa M).contDiff.comp contDiff_snd))
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p ∈ U2 (Mp M)
  · exact hχ.contDiffAt.mul ((Vin_cd hk (Mp M)).contDiffAt ((U2_open _).mem_nhds hp))
  · have hη := ηr_pos (Mp M)
    have hA := Ar_Mp M
    simp only [U2, mem_prod, mem_Ioo, not_and_or, not_lt] at hp
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    rcases hp with h | h
    · have h' : ηr (Mp M) / 8 < |p.1| := by
        rcases h with h | h
        · have hn : p.1 < 0 := by linarith
          rw [abs_of_neg hn]; linarith
        · have hn : 0 < p.1 := by linarith
          rw [abs_of_pos hn]; linarith
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds h']
        with q hq
      have : χe M q.1 = 0 := (χe M).zero_of_le_dist (by
        show ηr (Mp M) / 8 ≤ dist q.1 0
        rw [Real.dist_eq, sub_zero]; exact hq.le)
      simp [Vg, this]
    · have h' : |M| + 2 < |p.2| := by
        rcases h with h | h
        · have hn : p.2 < 0 := by linarith [abs_nonneg M]
          rw [abs_of_neg hn]; linarith
        · have hn : 0 < p.2 := by linarith [abs_nonneg M]
          rw [abs_of_pos hn]; linarith
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds h']
        with q hq
      have : χa M q.2 = 0 := (χa M).zero_of_le_dist (by
        show |M| + 2 ≤ dist q.2 0
        rw [Real.dist_eq, sub_zero]; exact hq.le)
      simp [Vg, this]

end PPF

open RoughSurfaceScattering PPF in
theorem solution (k : ℝ) (hk : 0 < k) (M : ℝ) :
    ∃ δ > 0, ∃ V : ℝ × ℝ → ℂ, ContDiff ℝ 4 V ∧
      ∀ z : R2, δ⁻¹ < |z 0| → -1 < z 1 → z 1 < M + 1 →
        Pimp k 1 z + (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
          Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        Complex.exp (Complex.I * k * |z 0|) * ((|z 0| ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * V (|z 0|⁻¹, z 1) := by
  set η' := ηr (Mp M) with hη'
  have hη := ηr_pos (Mp M)
  have hη1 : η' ≤ 1 := by
    have hA : 2 ≤ Ar (Mp M) := by unfold Ar; linarith [abs_nonneg (Mp M)]
    rw [hη', ηr, div_le_one (by linarith)]; linarith
  refine ⟨η' / 32, by positivity, Vg k M, Vg_cd hk M, fun z hz ha1 ha2 => ?_⟩
  set e0 := |z 0| with he0d
  set a := z 1 with had
  set r := ‖z‖ with hrd
  have he0 : 32 / η' < e0 := by rwa [inv_div] at hz
  have h32 : 32 ≤ 32 / η' := by rw [le_div_iff₀ hη]; nlinarith
  have he0p : 0 < e0 := by linarith
  set η := e0⁻¹ with hηd
  have hηe : η * e0 = 1 := inv_mul_cancel₀ he0p.ne'
  have hηp : 0 < η := inv_pos.mpr he0p
  have hηs : η < η' / 32 := by
    have := (div_lt_iff₀ hη).mp he0
    nlinarith
  have hr2 : r ^ 2 = e0 ^ 2 + a ^ 2 := by
    rw [hrd, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  set ρ := ρf (η, a) with hρd
  have hρ2 : ρ ^ 2 = 1 + a ^ 2 * η ^ 2 := by
    rw [hρd, ρf, Real.sq_sqrt (by positivity)]
  have hρp : 0 < ρ := ρf_pos _
  have hρ1 : 1 ≤ ρ := ρf_ge _
  have hrρ : r = e0 * ρ := by
    have h1 : (e0 * ρ) ^ 2 = r ^ 2 := by
      rw [mul_pow, hρ2, hr2]
      have : e0 ^ 2 * (a ^ 2 * η ^ 2) = a ^ 2 * (η * e0) ^ 2 := by ring
      rw [mul_add, this, hηe]; ring
    exact ((pow_left_inj₀ (by positivity) (norm_nonneg z) two_ne_zero).mp h1).symm
  have hr : 0 < r := by rw [hrρ]; positivity
  have hrg : e0 ≤ r := by rw [hrρ]; nlinarith
  have hra : 0 < r + a := by linarith
  have hAp := Ar_Mp M
  have hx : (r⁻¹, a) ∈ U2 (Mp M) := by
    have hri : r⁻¹ ≤ η := inv_anti₀ he0p hrg
    have hrip : 0 < r⁻¹ := inv_pos.mpr hr
    refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
    · rw [hAp]; linarith [abs_nonneg M]
    · rw [hAp]; linarith [le_abs_self M]
  have hP := pimp_id k z hr hra
  have hE := expand hk hx
  have hχe : χe M η = 1 := (χe M).one_of_mem_closedBall (by
    show η ∈ Metric.closedBall (0 : ℝ) (ηr (Mp M) / 16)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hηp]; linarith)
  have hχa : χa M a = 1 := (χa M).one_of_mem_closedBall (by
    show a ∈ Metric.closedBall (0 : ℝ) (|M| + 1)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    constructor <;> linarith [abs_nonneg M, le_abs_self M])
  have hηρ : η / ρ = r⁻¹ := by rw [hrρ, mul_inv, hηd]; ring
  have hexp : r = e0 + a ^ 2 * η / (1 + ρ) := by
    have h1 : (1 + ρ) * (r - e0) = a ^ 2 * η := by
      rw [hrρ]
      have : (1 + ρ) * (e0 * ρ - e0) = e0 * (ρ ^ 2 - 1) := by ring
      rw [this, hρ2]
      have : e0 * (1 + a ^ 2 * η ^ 2 - 1) = a ^ 2 * η * (η * e0) := by ring
      rw [this, hηe, mul_one]
    field_simp
    linarith
  have hpow : r ^ (-(1 / 2 : ℝ)) * r⁻¹ = e0 ^ (-(3 / 2 : ℝ)) * ρ ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr, ← Real.mul_rpow he0p.le hρp.le, ← hrρ]
    norm_num
  have hpowc : ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) =
      ((e0 ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ((ρ ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
    exact_mod_cast hpow
  have hI : (∫ u in Ioi (0 : ℝ), Fi k ((‖z‖⁻¹, z 1), u)) = Iint k (r⁻¹, a) := rfl
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hdist : ∀ X Y c : ℂ, X / (Real.pi : ℂ) * (-(Real.pi : ℂ) * c + Y) = -(X * c) + X * Y / Real.pi :=
    fun X Y c => by field_simp
  rw [hP, hI, hE, hdist]
  simp only [Vg, Vin, hχe, hχa, mul_one, Complex.ofReal_one, one_mul]
  rw [← hρd, hηρ]
  rw [show ((r : ℝ) : ℂ) = ((e0 + a ^ 2 * η / (1 + ρ) : ℝ) : ℂ) by rw [← hexp]]
  have hEx : Complex.exp (Complex.I * k * ((e0 + a ^ 2 * η / (1 + ρ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * k * (e0 : ℂ)) *
        Complex.exp (Complex.I * k * ((a ^ 2 * η / (1 + ρ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hEx]
  linear_combination (Complex.exp (Complex.I * k * (e0 : ℂ)) *
    Complex.exp (Complex.I * k * ((a ^ 2 * η / (1 + ρ) : ℝ) : ℂ)) * Kf k (r⁻¹, a) / Real.pi) * hpowc
