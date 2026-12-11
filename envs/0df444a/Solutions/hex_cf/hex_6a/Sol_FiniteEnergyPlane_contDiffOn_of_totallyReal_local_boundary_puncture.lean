-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_of_totallyReal_local_boundary_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T15:22:51.452782+00:00
-- url     : https://prove2.me/submissions/c1c86954-2fb1-41fe-b052-80fedcfe4cb0

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_bf.hex_50.Thm_FiniteEnergyPlane_exists_straighteningChart_of_injective_fderiv
import Theorems.hex_d5.hex_81.Thm_FiniteEnergyPlane_lintegral_sq_norm_fderiv_comp_eq_of_injOn
import Theorems.hex_84.hex_88.Thm_FiniteEnergyPlane_contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture
import Theorems.hex_bc.hex_de.Thm_FiniteEnergyPlane_isAlmostComplexOn_pullback_of_bijective_fderiv
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add



/-! B `contDiffOn_closedBall_of_totallyReal_boundary_puncture` c019ba7a: glue. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `‖I + w‖² - ‖I - w‖² = 4 Im w`. -/
theorem gbb2b_normSq_diff (w : ℂ) :
    ‖Complex.I + w‖ ^ 2 - ‖Complex.I - w‖ ^ 2 = 4 * w.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im]
  ring

theorem contDiffOn_of_totallyReal_local_boundary_puncture_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (rr : ℝ) (hrr : 0 < rr) (v : ℂ → E) (hvc : ContinuousOn v (closedBall 0 1 ∩ ball 1 rr))
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball 1 rr) \ {1}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 ∩ ball 1 rr) v)
    (hmaps : Set.MapsTo v (closedBall 0 1 ∩ ball 1 rr) O)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 rr, v z ∈ f '' K)
    (hE : ∫⁻ z in ball (0 : ℂ) 1 ∩ ball 1 rr, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) < ⊤)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * ‖fderiv ℝ v z‖ ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞ v (closedBall 0 1 ∩ ball 1 s) := by
  classical
  set D : Set ℂ := closedBall 0 1 ∩ ball 1 rr with hDdef
  have h1D : (1 : ℂ) ∈ D := ⟨by simp, mem_ball_self hrr⟩
  ------------------------------------------------------------------ chart
  obtain ⟨y₀, hy₀K, hfy₀⟩ := hb 1 ⟨by simp, mem_ball_self hrr⟩
  have hy₀U : y₀ ∈ U := hKU hy₀K
  obtain ⟨A, Φ, Ψ, S, T, -, hSo, hTo, hy₀S, hΦs, hΨs, hΦST, hΨTS, hΨΦ, hΦΨ, hbijΦ, hAy⟩ :=
    exists_straighteningChart_of_injective_fderiv f U hU hf y₀ hy₀U (hfimm y₀ hy₀U)
  have hv1 : v 1 = Φ (A y₀) := by rw [← hfy₀, (hAy y₀ hy₀S).2.1]
  have hv1T : v 1 ∈ T := by rw [hv1]; exact hΦST hy₀S
  have hv1O : v 1 ∈ O := hmaps h1D
  -- pulled-back structure
  set O' : Set E := S ∩ Φ ⁻¹' O with hO'def
  have hO'o : IsOpen O' := hΦs.continuousOn.isOpen_inter_preimage hSo hJ.1
  set J' : E → E →L[ℝ] E :=
    fun p => (fderiv ℝ Φ p).inverse.comp ((J (Φ p)).comp (fderiv ℝ Φ p)) with hJ'def
  obtain ⟨hJ', hholT, hcomplT⟩ := isAlmostComplexOn_pullback_of_bijective_fderiv J O hJ Φ O'
    hO'o (hΦs.mono Set.inter_subset_left) (fun x hx => hx.2) (fun p hp => hbijΦ p hp.1)
  ------------------------------------------------------------------ neighbourhood of v 1
  set K' : Set F := K ∩ (A ⁻¹' S)ᶜ with hK'def
  have hK'c : IsCompact K' := hK.inter_right (hSo.preimage A.continuous).isClosed_compl
  have hfK'c : IsCompact (f '' K') :=
    hK'c.image_of_continuousOn (hf.continuousOn.mono fun y hy => hKU hy.1)
  have hv1K' : v 1 ∉ f '' K' := by
    rintro ⟨y, hy, hyv⟩
    have : y = y₀ := hfinj (hKU hy.1) hy₀U (hyv.trans hfy₀.symm)
    exact hy.2 (this ▸ hy₀S)
  have hNo : IsOpen ((f '' K')ᶜ ∩ (T ∩ O)) :=
    hfK'c.isClosed.isOpen_compl.inter (hTo.inter hJ.1)
  obtain ⟨ε₀, hε₀, hε₀N⟩ := Metric.isOpen_iff.1 hNo (v 1) ⟨hv1K', hv1T, hv1O⟩
  set ε : ℝ := ε₀ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hcbN : closedBall (v 1) ε ⊆ (f '' K')ᶜ ∩ (T ∩ O) :=
    (closedBall_subset_ball (by linarith)).trans hε₀N
  -- bound on `DΨ`
  have hΨfc : ContinuousOn (fderiv ℝ Ψ) T := hΨs.continuousOn_fderiv_of_isOpen hTo (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (v 1) ε).exists_bound_of_continuousOn
    (hΨfc.mono fun x hx => (hcbN hx).2.1)
  set M : ℝ := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ x ∈ closedBall (v 1) ε, ‖fderiv ℝ Ψ x‖ ≤ M :=
    fun x hx => (hM₀ x hx).trans (le_max_left _ _)
  -- continuity of `v` at `1`
  obtain ⟨δ₁, hδ₁, hδv⟩ := Metric.continuousWithinAt_iff.1 (hvc 1 h1D) ε hε
  set δ : ℝ := min δ₁ rr with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hrr
  have hδr : δ ≤ rr := min_le_right _ _
  have hnear : ∀ z ∈ D, ‖z - 1‖ < δ → v z ∈ closedBall (v 1) ε := fun z hz hzd =>
    ball_subset_closedBall (hδv hz (by rw [dist_eq_norm]; exact hzd.trans_le (min_le_left _ _)))
  have hnT : ∀ z ∈ D, ‖z - 1‖ < δ → v z ∈ T := fun z hz hzd => (hcbN (hnear z hz hzd)).2.1
  have hbdA : ∀ z ∈ sphere (0 : ℂ) 1, ‖z - 1‖ < δ →
      ∃ y ∈ K, A y ∈ S ∧ v z = f y := by
    intro z hz hzd
    have hzB : z ∈ ball (1 : ℂ) rr := by
      rw [mem_ball, dist_eq_norm]; exact hzd.trans_le hδr
    obtain ⟨y, hyK, hyv⟩ := hb z ⟨hz, hzB⟩
    refine ⟨y, hyK, ?_, hyv.symm⟩
    by_contra hyS
    exact (hcbN (hnear z ⟨sphere_subset_closedBall hz, hzB⟩ hzd)).1 ⟨y, ⟨hyK, hyS⟩, hyv⟩
  obtain ⟨r₀, hr₀, C, hC⟩ := hG
  ------------------------------------------------------------------ Möbius map
  set m : ℂ → ℂ := fun w => (Complex.I - w) / (Complex.I + w) with hm
  have hden : ∀ w : ℂ, 0 ≤ w.im → Complex.I + w ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hnI1 : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖Complex.I + w‖ := fun w hw => by
    have h := Complex.abs_im_le_norm (Complex.I + w)
    simp only [Complex.add_im, Complex.I_im] at h
    rw [abs_of_nonneg (by linarith)] at h
    linarith
  have hnI : ∀ w : ℂ, 0 ≤ w.im → 0 < ‖Complex.I + w‖ := fun w hw =>
    lt_of_lt_of_le one_pos (hnI1 w hw)
  have hmn : ∀ w : ℂ, ‖m w‖ = ‖Complex.I - w‖ / ‖Complex.I + w‖ := fun w => by
    simp only [hm, norm_div]
  have hmle : ∀ w : ℂ, 0 ≤ w.im → ‖m w‖ ≤ 1 := fun w hw => by
    rw [hmn w, div_le_one (hnI w hw)]
    have h := gbb2b_normSq_diff w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmlt : ∀ w : ℂ, 0 < w.im → ‖m w‖ < 1 := fun w hw => by
    rw [hmn w, div_lt_one (hnI w hw.le)]
    have h := gbb2b_normSq_diff w
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmsub : ∀ w : ℂ, 0 ≤ w.im → m w - 1 = -2 * w / (Complex.I + w) := fun w hw => by
    simp only [hm]; field_simp [hden w hw]; ring
  have hmsubn : ∀ w : ℂ, 0 ≤ w.im → ‖m w - 1‖ = 2 * ‖w‖ / ‖Complex.I + w‖ := fun w hw => by
    rw [hmsub w hw, norm_div, norm_mul, norm_neg]; norm_num
  have hmsub2 : ∀ w : ℂ, 0 ≤ w.im → ‖m w - 1‖ ≤ 2 * ‖w‖ := fun w hw => by
    rw [hmsubn w hw]
    exact div_le_self (by positivity) (hnI1 w hw)
  have hmne : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → m w ≠ 1 := fun w hw hw0 h => by
    have h2 := hmsubn w hw
    rw [h, sub_self, norm_zero] at h2
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have : 0 < 2 * ‖w‖ / ‖Complex.I + w‖ :=
      div_pos (by linarith) (hnI w hw)
    rw [← h2] at this
    exact lt_irrefl _ this
  have hmdiff : ∀ w : ℂ, 0 ≤ w.im → HasDerivAt m
      ((-1 * (Complex.I + w) - (Complex.I - w) * 1) / (Complex.I + w) ^ 2) w := fun w hw => by
    have h1 : HasDerivAt (fun x : ℂ => Complex.I - x) (-1) w := by
      exact ((hasDerivAt_const w Complex.I).sub (hasDerivAt_id' w)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℂ => Complex.I + x) 1 w := by
      exact ((hasDerivAt_const w Complex.I).add (hasDerivAt_id' w)).congr_deriv (by ring)
    exact h1.div h2 (hden w hw)
  have hmderivn : ∀ w : ℂ, 0 ≤ w.im →
      ‖w‖ * ‖(-1 * (Complex.I + w) - (Complex.I - w) * 1) / (Complex.I + w) ^ 2‖ ≤
        ‖m w - 1‖ := fun w hw => by
    have he : (-1 * (Complex.I + w) - (Complex.I - w) * 1) / (Complex.I + w) ^ 2 =
        -2 * Complex.I / (Complex.I + w) ^ 2 := by ring
    rw [he, hmsubn w hw, norm_div, norm_mul, norm_neg, Complex.norm_I, norm_pow]
    have hI := hnI w hw
    have hI1 := hnI1 w hw
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hI]
    nlinarith [norm_nonneg w, mul_nonneg (mul_nonneg (norm_nonneg w) hI.le) (sub_nonneg.2 hI1)]
  set Hc : ℝ → Set ℂ := fun ρ => {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} with hHc
  set Hp : ℝ → Set ℂ := fun ρ => {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} with hHp
  have hHpo : ∀ ρ, IsOpen (Hp ρ) := fun ρ =>
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  set ρ : ℝ := min (δ / 2) (r₀ / 2) with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hmρ : ∀ w ∈ Hc ρ, m w ∈ D ∧ ‖m w - 1‖ < δ ∧ ‖m w - 1‖ < r₀ := by
    intro w hw
    have h2 := hmsub2 w hw.2
    refine ⟨⟨mem_closedBall_zero_iff.2 (hmle w hw.2), ?_⟩, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      have : ρ ≤ δ / 2 := min_le_left _ _
      linarith [hw.1]
    · have : ρ ≤ δ / 2 := min_le_left _ _
      linarith [hw.1]
    · have : ρ ≤ r₀ / 2 := min_le_right _ _
      linarith [hw.1]
  have hmcd : ContDiffOn ℝ ∞ m (Hc ρ) := by
    have h : ContDiffOn ℂ ∞ m (Hc ρ) :=
      (contDiffOn_const.sub contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
        fun w hw => hden w hw.2
    exact h.restrict_scalars ℝ
  ------------------------------------------------------------------ the half-disk map
  set u : ℂ → E := fun w => Ψ (v (m w)) with hudef
  have hvmT : ∀ w ∈ Hc ρ, v (m w) ∈ T := fun w hw =>
    hnT _ (hmρ w hw).1 (hmρ w hw).2.1
  have huS : ∀ w ∈ Hc ρ, u w ∈ S := fun w hw => hΨTS (hvmT w hw)
  have hΦu : ∀ w ∈ Hc ρ, Φ (u w) = v (m w) := fun w hw => hΦΨ _ (hvmT w hw)
  have huO' : Set.MapsTo u (Hc ρ) O' := fun w hw => ⟨huS w hw, by
    show Φ (u w) ∈ O
    rw [hΦu w hw]; exact hmaps (hmρ w hw).1⟩
  have hc : ContinuousOn u (Hc ρ) :=
    hΨs.continuousOn.comp (hvc.comp hmcd.continuousOn fun w hw => (hmρ w hw).1)
      fun w hw => hvmT w hw
  have hs : ContDiffOn ℝ ∞ u (Hc ρ \ {0}) := by
    refine hΨs.comp (hv.comp (hmcd.mono Set.diff_subset) ?_) fun w hw => hvmT w hw.1
    intro w hw
    exact ⟨(hmρ w hw.1).1, hmne w hw.1.2 hw.2⟩
  have hHpHc : ∀ w ∈ Hp ρ, w ∈ Hc ρ \ {0} := fun w hw =>
    ⟨⟨hw.1, hw.2.le⟩, fun h => by
      rw [Set.mem_singleton_iff] at h; rw [h] at hw; exact absurd hw.2 (by simp)⟩
  have hmball : ∀ w ∈ Hp ρ, m w ∈ ball (0 : ℂ) 1 ∩ ball 1 rr := fun w hw =>
    ⟨mem_ball_zero_iff.2 (hmlt w hw.2), (hmρ w ⟨hw.1, hw.2.le⟩).1.2⟩
  -- holomorphy
  have hvm_hol : JHolomorphic.IsJHolomorphicOn J (Hp ρ) (fun w => v (m w)) :=
    isJHolomorphicOn_comp_of_differentiableAt J (ball 0 1 ∩ ball 1 rr) (Hp ρ) v hhol
      (fun z hz => hJ.2.2 (v z) (hmaps ⟨ball_subset_closedBall hz.1, hz.2⟩)) m
      (fun w hw => ⟨(hmdiff w hw.2.le).differentiableAt, hmball w hw⟩)
  have hΦu_hol : JHolomorphic.IsJHolomorphicOn J (Hp ρ) (fun w => Φ (u w)) := by
    intro w hw
    have hev : (fun w => Φ (u w)) =ᶠ[𝓝 w] (fun w => v (m w)) :=
      Filter.eventually_of_mem ((hHpo ρ).mem_nhds hw) fun x hx => hΦu x ⟨hx.1, hx.2.le⟩
    obtain ⟨hd, hdb⟩ := hvm_hol w hw
    refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    show fderiv ℝ (fun w => Φ (u w)) w 1 + J (Φ (u w)) (fderiv ℝ (fun w => Φ (u w)) w Complex.I) = 0
    rw [hev.fderiv_eq, hΦu w ⟨hw.1, hw.2.le⟩]
    exact hdb
  have hudiff : ∀ w ∈ Hp ρ, DifferentiableAt ℝ u w := fun w hw =>
    ((hs.mono fun x hx => hHpHc x hx).differentiableOn (by simp) w hw).differentiableAt
      ((hHpo ρ).mem_nhds hw)
  have hhol' : JHolomorphic.IsJHolomorphicOn J' (Hp ρ) u :=
    hholT (Hp ρ) u (fun w hw => huO' ⟨hw.1, hw.2.le⟩) hudiff hΦu_hol
  -- boundary values
  set L : Submodule ℝ E := LinearMap.range (A : F →ₗ[ℝ] E) with hLdef
  have hreal : ∀ w : ℂ, ‖w‖ < ρ → w.im = 0 →
      ∃ y ∈ K, A y ∈ S ∧ u w = A y ∧ v (m w) = f y := by
    intro w hw hwim
    have hwH : w ∈ Hc ρ := ⟨hw, hwim.ge⟩
    have hsph : m w ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hmn w, div_eq_one_iff_eq (hnI w hwim.ge).ne']
      have h := gbb2b_normSq_diff w
      rw [hwim, mul_zero, sub_eq_zero] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.symm
    obtain ⟨y, hyK, hyS, hyv⟩ := hbdA _ hsph (hmρ w hwH).2.1
    refine ⟨y, hyK, hyS, ?_, hyv⟩
    show Ψ (v (m w)) = A y
    rw [hyv, ← (hAy y hyS).2.1, hΨΦ _ hyS]
  have hbdry : ∀ w : ℂ, ‖w‖ < ρ → w.im = 0 → u w ∈ L := by
    intro w hw hwim
    obtain ⟨y, -, -, huy, -⟩ := hreal w hw hwim
    rw [huy]; exact LinearMap.mem_range_self _ _
  have hLc : ∀ w : ℂ, ‖w‖ < ρ → w.im = 0 → IsCompl L (L.map (J' (u w) : E →ₗ[ℝ] E)) := by
    intro w hw hwim
    obtain ⟨y, hyK, hyS, huy, hyv⟩ := hreal w hw hwim
    obtain ⟨-, hΦy, hdΦy⟩ := hAy y hyS
    have hp : A y ∈ O' := huy ▸ huO' ⟨hw, hwim.ge⟩
    have hmap : L.map (fderiv ℝ Φ (A y) : E →ₗ[ℝ] E) = LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E) := by
      rw [hLdef, ← LinearMap.range_comp, ← hdΦy]
      rfl
    have h := hcomplT (A y) hp L (by rw [hmap, hΦy]; exact htr y hyK)
    rw [huy]; exact h
  -- Dirichlet integral and gradient bound
  have hDu : ∀ w ∈ Hp ρ, ‖fderiv ℝ u w‖ ≤ M * (‖(-1 * (Complex.I + w) - (Complex.I - w) * 1) /
      (Complex.I + w) ^ 2‖ * ‖fderiv ℝ v (m w)‖) ∧
      ‖fderiv ℝ u w‖ ≤ M * ‖fderiv ℝ (fun w => v (m w)) w‖ := by
    intro w hw
    have hwc : w ∈ Hc ρ := ⟨hw.1, hw.2.le⟩
    have hΨd : DifferentiableAt ℝ Ψ (v (m w)) :=
      (hΨs.differentiableOn (by simp) _ (hvmT w hwc)).differentiableAt
        (hTo.mem_nhds (hvmT w hwc))
    have hvd : DifferentiableAt ℝ v (m w) := (hhol (m w) (hmball w hw)).1
    have hmd := hmdiff w hw.2.le
    have hvmd : HasFDerivAt (fun w => v (m w)) ((fderiv ℝ v (m w)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ
          ((-1 * (Complex.I + w) - (Complex.I - w) * 1) / (Complex.I + w) ^ 2)).restrictScalars ℝ))
        w := hvd.hasFDerivAt.comp w (hmd.hasFDerivAt.restrictScalars ℝ)
    have hud : fderiv ℝ u w = (fderiv ℝ Ψ (v (m w))).comp (fderiv ℝ (fun w => v (m w)) w) :=
      (hΨd.hasFDerivAt.comp w hvmd.differentiableAt.hasFDerivAt).fderiv
    have hΨM : ‖fderiv ℝ Ψ (v (m w))‖ ≤ M := hM _ (hnear _ (hmρ w hwc).1 (hmρ w hwc).2.1)
    have h1 : ‖fderiv ℝ u w‖ ≤ M * ‖fderiv ℝ (fun w => v (m w)) w‖ := by
      rw [hud]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hΨM (norm_nonneg _))
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left ?_ hM0), h1⟩
    rw [hvmd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    simp [norm_smul, mul_comm]
  have hEu : ∫⁻ z in Hp ρ, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) < ⊤ := by
    have hmeas : MeasurableSet (Hp ρ) := (hHpo ρ).measurableSet
    have hminj : Set.InjOn m (Hp ρ) := by
      intro w₁ hw₁ w₂ hw₂ h
      have h1 := hden w₁ hw₁.2.le
      have h2 := hden w₂ hw₂.2.le
      simp only [hm] at h
      rw [div_eq_div_iff h1 h2] at h
      have : (2 * Complex.I) * (w₂ - w₁) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h3 | h3
      · simp at h3
      · exact (sub_eq_zero.1 h3).symm
    have hcv := lintegral_sq_norm_fderiv_comp_eq_of_injOn v m (Hp ρ) hmeas
      (fun w hw => (hmdiff w hw.2.le).differentiableAt) hminj
      (fun w hw => (hhol (m w) (hmball w hw)).1)
    calc ∫⁻ z in Hp ρ, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)
        ≤ ∫⁻ z in Hp ρ, ENNReal.ofReal (M ^ 2) *
            ENNReal.ofReal (‖fderiv ℝ (fun w => v (m w)) z‖ ^ 2) := by
          refine setLIntegral_mono' hmeas fun z hz => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hDu z hz).2 2
      _ = ENNReal.ofReal (M ^ 2) *
            ∫⁻ z in Hp ρ, ENNReal.ofReal (‖fderiv ℝ (fun w => v (m w)) z‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (M ^ 2) * ∫⁻ z in m '' Hp ρ, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := by
          rw [hcv]
      _ ≤ ENNReal.ofReal (M ^ 2) *
            ∫⁻ z in ball (0 : ℂ) 1 ∩ ball 1 rr, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := by
          gcongr
          rintro _ ⟨w, hw, rfl⟩
          exact hmball w hw
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  have hGu : ∃ C' : ℝ, ∀ z : ℂ, ‖z‖ < ρ → 0 < z.im → ‖z‖ * ‖fderiv ℝ u z‖ ≤ C' := by
    refine ⟨M * |C|, fun w hw hwim => ?_⟩
    have hwp : w ∈ Hp ρ := ⟨hw, hwim⟩
    have hwc : w ∈ Hc ρ := ⟨hw, hwim.le⟩
    have h1 := (hDu w hwp).1
    have h2 := hmderivn w hwim.le
    have h3 : ‖m w - 1‖ * ‖fderiv ℝ v (m w)‖ ≤ |C| :=
      (hC (m w) (hmball w hwp).1 (hmρ w hwc).2.2).trans (le_abs_self C)
    calc ‖w‖ * ‖fderiv ℝ u w‖
        ≤ ‖w‖ * (M * (‖(-1 * (Complex.I + w) - (Complex.I - w) * 1) /
            (Complex.I + w) ^ 2‖ * ‖fderiv ℝ v (m w)‖)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = M * ((‖w‖ * ‖(-1 * (Complex.I + w) - (Complex.I - w) * 1) /
            (Complex.I + w) ^ 2‖) * ‖fderiv ℝ v (m w)‖) := by ring
      _ ≤ M * (‖m w - 1‖ * ‖fderiv ℝ v (m w)‖) := by
          gcongr
      _ ≤ M * |C| := mul_le_mul_of_nonneg_left h3 hM0
  ------------------------------------------------------------------ the core
  obtain ⟨r, hr, hur⟩ := contDiffOn_halfDisk_of_isJHolomorphicOn_of_puncture J' O' hJ' L ρ hρ u
    hc hs hhol' (fun w hw => huO' hw) hbdry hLc hEu hGu
  ------------------------------------------------------------------ back to `v`
  set n : ℂ → ℂ := fun z => Complex.I * (1 - z) / (1 + z) with hndef
  set δ₂ : ℝ := min r (min δ 1) with hδ₂def
  have hδ₂ : 0 < δ₂ := lt_min hr (lt_min hδ one_pos)
  have hδ₂r : δ₂ ≤ r := min_le_left _ _
  have hδ₂δ : δ₂ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂1 : δ₂ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h1z : ∀ z : ℂ, ‖z - 1‖ < 1 → 1 ≤ ‖1 + z‖ := fun z hz => by
    have h := norm_sub_norm_le (2 : ℂ) (1 - z)
    have e2 : (2 : ℂ) - (1 - z) = 1 + z := by ring
    rw [e2] at h
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_sub_rev] at hz
    linarith
  have h1z0 : ∀ z : ℂ, ‖z - 1‖ < 1 → 1 + z ≠ 0 := fun z hz h => by
    have := h1z z hz; rw [h, norm_zero] at this; linarith
  have hmn' : ∀ z : ℂ, ‖z - 1‖ < 1 → m (n z) = z := by
    intro z hz
    have hz0 := h1z0 z hz
    have hIw : Complex.I + n z = 2 * Complex.I / (1 + z) := by
      rw [hndef]; field_simp; ring
    have hIw0 : Complex.I + n z ≠ 0 := by
      rw [hIw]; exact div_ne_zero (by simp) hz0
    simp only [hm]
    rw [div_eq_iff hIw0, hIw, hndef]
    field_simp
    ring
  have hnH : ∀ z ∈ D, ‖z - 1‖ < δ₂ → n z ∈ Hc r := by
    intro z hz hzd
    have hz1 : ‖z - 1‖ < 1 := lt_of_lt_of_le hzd hδ₂1
    refine ⟨?_, ?_⟩
    · have : ‖n z‖ ≤ ‖z - 1‖ := by
        rw [hndef, norm_div, norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
        exact div_le_self (norm_nonneg _) (h1z z hz1)
      linarith
    · by_contra hneg
      push_neg at hneg
      have h := gbb2b_normSq_diff (n z)
      have hlt : ‖Complex.I + n z‖ < ‖Complex.I - n z‖ :=
        (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
      have hpos : 0 < ‖Complex.I + n z‖ := by
        rw [norm_pos_iff]
        intro h0
        have := hmn' z hz1
        simp only [hm, h0, div_zero] at this
        rw [← this] at hz1; norm_num at hz1
      have hgt : 1 < ‖m (n z)‖ := by
        rw [hmn, one_lt_div hpos]; exact hlt
      rw [hmn' z hz1] at hgt
      have := mem_closedBall_zero_iff.1 hz.1
      linarith
  have hn1 : n 1 = 0 := by simp [hndef]
  have hncd : ContDiffAt ℝ ∞ n 1 := by
    have h : ContDiffAt ℂ ∞ n 1 :=
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).div
        (contDiffAt_const.add contDiffAt_id) (by norm_num)
    exact h.restrict_scalars ℝ
  have hu0 : (0 : ℂ) ∈ Hc r := ⟨by simpa using hr, le_refl _⟩
  have hu0c : ContDiffWithinAt ℝ ∞ u (Hc r) (n 1) := by
    rw [hn1]; exact hur 0 hu0
  have hun : ContDiffWithinAt ℝ ∞ (fun z => u (n z)) (D ∩ ball 1 δ₂) 1 :=
    hu0c.comp 1 hncd.contDiffWithinAt fun z hz =>
      hnH z hz.1 (by rw [← dist_eq_norm]; exact hz.2)
  have hu0S : u 0 ∈ S := huS 0 ⟨by simpa using hρ, le_refl _⟩
  have hΦc : ContDiffAt ℝ ∞ Φ (u (n 1)) := by
    rw [hn1]; exact hΦs.contDiffAt (hSo.mem_nhds hu0S)
  have hg : ContDiffWithinAt ℝ ∞ (fun z => Φ (u (n z))) D 1 :=
    (contDiffWithinAt_inter (ball_mem_nhds 1 hδ₂)).1 (hΦc.comp_contDiffWithinAt 1 hun)
  have hveq : ∀ z ∈ D, ‖z - 1‖ < δ₂ → v z = Φ (u (n z)) := by
    intro z hz hzd
    have hz1 : ‖z - 1‖ < 1 := lt_of_lt_of_le hzd hδ₂1
    show v z = Φ (Ψ (v (m (n z))))
    rw [hmn' z hz1, hΦΨ _ (hnT z hz (lt_of_lt_of_le hzd hδ₂δ))]
  have hv1c : ContDiffWithinAt ℝ ∞ v D 1 := by
    refine hg.congr_of_eventuallyEq ?_ (hveq 1 h1D (by simpa using hδ₂))
    filter_upwards [inter_mem_nhdsWithin D (ball_mem_nhds (1 : ℂ) hδ₂),
      self_mem_nhdsWithin] with z hz hzD
    exact hveq z hzD (by rw [← dist_eq_norm]; exact hz.2)
  refine ⟨rr, hrr, fun z hz => ?_⟩
  by_cases hz1 : z = 1
  · rw [hz1]; exact hv1c
  · have h := hv z ⟨hz, hz1⟩
    exact (contDiffWithinAt_inter (isOpen_compl_singleton.mem_nhds hz1)).1 h

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (r : ℝ) (hr : 0 < r) (v : ℂ → E) (hvc : ContinuousOn v (closedBall 0 1 ∩ ball 1 r))
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 ∩ ball 1 r) v)
    (hmaps : Set.MapsTo v (closedBall 0 1 ∩ ball 1 r) O)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, v z ∈ f '' K)
    (hE : ∫⁻ z in ball (0 : ℂ) 1 ∩ ball 1 r, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) < ⊤)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * ‖fderiv ℝ v z‖ ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞ v (closedBall 0 1 ∩ ball 1 s) :=
  contDiffOn_of_totallyReal_local_boundary_puncture_aux J O hJ f U hU hf hfinj hfimm K hK hKU htr r hr v hvc hv hhol hmaps hb hE hG
