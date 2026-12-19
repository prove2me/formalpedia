-- Prove2me | solution 2 for FiniteEnergyPlane.exists_fredholm_chart_loopClose_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:01:59.302844+00:00
-- url     : https://prove2.me/submissions/e03f280f-3de0-49e1-bbb9-cbb0888a4624
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_66.hex_fc.Thm_FiniteEnergyPlane_exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk
import Theorems.hex_42.hex_30.Thm_FiniteEnergyPlane_isExpC1Close_of_loopClose_puncturedDisk
import Theorems.hex_7a.hex_dd.Thm_FredholmBanach_isOpen_isFredholm_index_locallyConstant
import Theorems.hex_d0.hex_37.Thm_FredholmBanach_surjective_of_approx_preimage



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Surjectivity of a continuous linear map between Banach spaces is an open condition. -/
theorem K15L_eventually_range_eq_top {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : X →L[ℝ] Y) (hf : f.range = ⊤) : ∀ᶠ g in 𝓝 f, g.range = ⊤ := by
  obtain ⟨fs, hfs⟩ := f.exists_nonlinearRightInverse_of_surjective hf
  set C : ℝ := (fs.nnnorm : ℝ) with hCdef
  have hC : 0 < C := hfs
  have hball : Metric.ball f (1 / (2 * C)) ∈ 𝓝 f := Metric.ball_mem_nhds f (by positivity)
  filter_upwards [hball] with g hg
  have hg' : ‖g - f‖ < 1 / (2 * C) := by rwa [Metric.mem_ball, dist_eq_norm] at hg
  have hsurj : Function.Surjective g := by
    refine FredholmBanach.surjective_of_approx_preimage (𝕜 := ℝ) g (C := C) (fun y hy => ?_)
    refine ⟨fs y, ?_, ?_⟩
    · calc ‖fs y‖ ≤ C * ‖y‖ := fs.bound y
        _ ≤ C * 1 := by gcongr
        _ = C := mul_one C
    · have h1 : g (fs y) - y = (g - f) (fs y) := by
        rw [ContinuousLinearMap.sub_apply, fs.right_inv y]
      rw [h1]
      have hfy : ‖fs y‖ ≤ C := by
        calc ‖fs y‖ ≤ C * ‖y‖ := fs.bound y
          _ ≤ C * 1 := by gcongr
          _ = C := mul_one C
      calc ‖(g - f) (fs y)‖ ≤ ‖g - f‖ * ‖fs y‖ := (g - f).le_opNorm _
        _ ≤ (1 / (2 * C)) * C := by gcongr
        _ = 1 / 2 := by field_simp
  exact LinearMap.range_eq_top.mpr hsurj

theorem exists_fredholm_chart_loopClose_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ (E Z : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : CompleteSpace Z) (U : Set (Λ × E)) (F : Λ × E → Z),
      IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
      (∀ q ∈ U, F q = 0 →
        (fderiv ℝ F q).range = ⊤ ∧
          ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
          FredholmBanach.index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < η →
        (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
          ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
            dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
              (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
        (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
          dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
        ∃ x : E, (p, x) ∈ U ∧ F (p, x) = 0 := by
  obtain ⟨E, Z, i1, i2, i3, i4, i5, i6, i7, U₀, F, x₀, hU₀, hx₀, hF, -, hon, hfr, hind, hcap⟩ :=
    exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth
      hrich p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
  obtain ⟨α, hα, r₁, hr₁, hup⟩ := isExpC1Close_of_loopClose_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
  obtain ⟨r₀, hr₀, hcap'⟩ := hcap α hα
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  have hcont : ContinuousOn (fderiv ℝ F) U₀ := hF.continuousOn_fderiv_of_isOpen hU₀ le_rfl
  have hcontAt : ContinuousAt (fderiv ℝ F) (p₀, x₀) := hcont.continuousAt (hU₀.mem_nhds hx₀)
  have hinr : ContinuousAt (fun q => (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) (p₀, x₀) :=
    hcontAt.clm_comp continuousAt_const
  have hfo := FredholmBanach.isOpen_isFredholm_index_locallyConstant (𝕜 := ℝ) (E := E) (F := Z)
  have h1 : ∀ᶠ q in 𝓝 (p₀, x₀), (fderiv ℝ F q).range = ⊤ :=
    hcontAt.eventually (K15L_eventually_range_eq_top _ hon)
  have h2 : ∀ᶠ q in 𝓝 (p₀, x₀),
      ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm :=
    hinr.eventually (hfo.1.mem_nhds hfr)
  have h3 : ∀ᶠ q in 𝓝 (p₀, x₀),
      FredholmBanach.index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) =
        FredholmBanach.index ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)) :=
    hinr.eventually (hfo.2 _ hfr)
  have h4 : ∀ᶠ q in 𝓝 (p₀, x₀), q ∈ U₀ := hU₀.mem_nhds hx₀
  obtain ⟨W, hWsub, hWo, hW0⟩ := _root_.mem_nhds_iff.1 (h1.and (h2.and (h3.and h4)))
  obtain ⟨ε', hε', hcapW⟩ := hcap' (min r₀ r₁) hr (min_le_left _ _) W (hWo.mem_nhds hW0)
  obtain ⟨ε₁, hε₁, hup'⟩ := hup (min r₀ r₁) hr (min_le_right _ _) ε' hε'
  refine ⟨E, Z, i1, i2, i3, i4, i5, i6, i7, W, F, hWo, hF.mono fun q hq => (hWsub hq).2.2.2,
    ?_, min ε₁ ε', lt_min hε₁ hε', ?_⟩
  · intro q hq _
    obtain ⟨ha, hb, hc, -⟩ := hWsub hq
    exact ⟨ha, hb, by rw [hc]; exact hind⟩
  · intro η hη hηε p hp Γ u hΓ hu hemb hpos hend hpp hends hfar hloop
    have hcl := hup' η hη (hηε.trans (min_le_left _ _)) p hp Γ u hΓ hu hemb hpos hend hpp hends
      hfar hloop
    exact hcapW p hp Γ u hΓ hu hemb hpos hend (hpp.trans_le (hηε.trans (min_le_right _ _))) hcl
      (by
        obtain ⟨c, c₀, hc, hc₀, hd⟩ := hloop
        exact ⟨c, c₀, hc, hc₀, fun t => (hd t).trans_le (hηε.trans (min_le_right _ _))⟩)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ (E Z : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : CompleteSpace Z) (U : Set (Λ × E)) (F : Λ × E → Z),
      IsOpen U ∧ ContDiffOn ℝ 1 F U ∧
      (∀ q ∈ U, F q = 0 →
        (fderiv ℝ F q).range = ⊤ ∧
          ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
          FredholmBanach.index ((fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < η →
        (∃ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) ∧
          ∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
            dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
              (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
        (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
          dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < η) →
        ∃ x : E, (p, x) ∈ U ∧ F (p, x) = 0 :=
  exists_fredholm_chart_loopClose_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth hrich p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
