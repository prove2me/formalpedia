-- Prove2me | solution 1 for FiniteEnergyPlane.endCoord_close_compactRange_of_close_puncturedDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-15T23:23:23.418477+00:00
-- url     : https://prove2.me/submissions/edc9f517-ef47-4066-87e2-d96e8e858616

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.Basic
import Theorems.hex_92.hex_ae.Thm_FiniteEnergyPlane_tendstoUniformlyOn_of_dist_symplCoord_lt
import Theorems.hex_d5.hex_49.Thm_FiniteEnergyPlane_exists_pos_closedBall_subset_ball_of_finset
import Theorems.hex_96.hex_33.Thm_JHolomorphic_tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
import Theorems.hex_45.hex_c0.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_jtilde_of_tendsto



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

noncomputable section

/-- The real-linear map `q ↦ -2π (q.1 + i q.2)`. -/
def midLc : ℝ × ℝ →L[ℝ] ℂ :=
  (-(2 * π : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem midLc_apply (q : ℝ × ℝ) : midLc q = -(2 * π : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by
  simp [midLc]
  ring

theorem midLc_add (q c : ℝ × ℝ) :
    Complex.exp (midLc (q + c)) = Complex.exp (midLc q) * Complex.exp (midLc c) := by
  rw [map_add, Complex.exp_add]

theorem mid_cyl_eq (z : ℂ) (q : ℝ × ℝ) :
    cylEndAt z q.1 q.2 = z + Complex.exp (midLc q) := by
  rw [midLc_apply]
  simp only [cylEndAt, cwLoop]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mid_norm_cyl (q : ℝ × ℝ) : ‖Complex.exp (midLc q)‖ = Real.exp (-(2 * π * q.1)) := by
  rw [Complex.norm_exp, midLc_apply]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im]
  norm_num

theorem mid_hasFDerivAt_cyl (z : ℂ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => z + Complex.exp (midLc q))
      (Complex.exp (midLc q) • midLc) q := by
  have h := (midLc.hasFDerivAt (x := q)).cexp
  simpa using h.const_add z

theorem mid_fderiv_endCoord (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ)
    (hd : DifferentiableAt ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))) :
    fderiv ℝ (endCoord H u z) q =
      (fderiv ℝ (fun y => symplCoord H (u y)) (z + Complex.exp (midLc q))).comp
        (Complex.exp (midLc q) • midLc) := by
  have he : endCoord H u z = (fun y => symplCoord H (u y)) ∘
      (fun q : ℝ × ℝ => z + Complex.exp (midLc q)) := by
    funext q'
    simp only [endCoord, Function.comp_apply, mid_cyl_eq]
  rw [he]
  exact (hd.hasFDerivAt.comp q (mid_hasFDerivAt_cyl z q)).fderiv

theorem mid_endCoord_eq (H : V 1 → ℝ) (u : ℂ → V 1) (z : ℂ) (q : ℝ × ℝ) :
    endCoord H u z q = symplCoord H (u (z + Complex.exp (midLc q))) := by
  simp only [endCoord, mid_cyl_eq]

/-- `y ↦ (aCoord y, proj y)` is smooth on `y ≠ 0` and inverted by `(a, x) ↦ e^{2a} x`. -/
theorem mid_symplCoord (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ContDiffOn ℝ ∞ (symplCoord H) {y | y ≠ 0} ∧
      ∀ y : V 1, y ≠ 0 → Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y := by
  obtain ⟨-, hp, ha, hrep, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  refine ⟨ha.prodMk hp, fun y hy => ?_⟩
  exact ((hrep y hy).2).symm

theorem mid_continuous_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous fun x : (ℂ →L[ℝ] F) × ℂ => x.1.comp (x.2 • midLc) :=
  continuous_fst.clm_comp (continuous_snd.smul continuous_const)

end

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem mid_pigeon {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ a : α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hfr : ∃ᶠ k in atTop, f k = a :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 ha)
  obtain ⟨φ, hφ, hφa⟩ := Filter.extraction_of_frequently_atTop hfr
  exact ⟨a, φ, hφ, hφa⟩

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 1000000 in
theorem endCoord_close_compactRange_of_close_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ S : ℝ, ∀ ε' : ℝ, 0 < ε' → ∃ κ : ℝ, 0 < κ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η → ∀ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) →
          (∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          ∀ z : Γ, ∀ c : ℝ × ℝ, ‖c‖ < κ → ∀ q : ℝ × ℝ,
            Real.exp (-(2 * Real.pi * q.1)) < 2 * r₂ → q.1 ≤ S →
            dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ ε' ∧
              ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
                ε' := by
  classical
  have hJ₀ : IsCompatibleXiStructure H (J p₀) := hcomp p₀ hp₀
  obtain ⟨hsc, hscinv⟩ := mid_symplCoord H hH (J p₀) hJ₀
  have hOopen : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hscfd : ContinuousOn (fderiv ℝ (symplCoord H)) {y : V 1 | y ≠ 0} :=
    hsc.continuousOn_fderiv_of_isOpen hOopen (by simp)
  have hscd : ∀ y : V 1, y ≠ 0 → DifferentiableAt ℝ (symplCoord H) y := fun y hy =>
    (hsc.differentiableOn (by simp) y hy).differentiableAt (hOopen.mem_nhds hy)
  obtain ⟨hΓ₀sub, hu₀s, hu₀ne, -, -, -⟩ := hu₀
  obtain ⟨r₂, hr₂, hr₂sep⟩ : ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ z' ∈ Γ₀, closedBall z' (8 * r₂) ⊆ ball 0 1 ∧
      ∀ z'' ∈ Γ₀, z'' ≠ z' → 8 * r₂ ≤ dist z' z'' := by
    obtain ⟨r, hr, hrsep⟩ := exists_pos_closedBall_subset_ball_of_finset Γ₀ hΓ₀sub
    exact ⟨r / 8, by positivity, by rw [show 8 * (r / 8) = r by ring]; exact hrsep⟩
  refine ⟨r₂, hr₂, fun S ε' hε' => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hkpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose η hη hηε p hp Γ u hΓ hu hemb hpos hend hpp σ hσ hends hfar z c hc q hq1 hqS hfail using
    fun k : ℕ => hcon _ (hkpos k) _ (hkpos k)
  have hinv0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hηlim : Tendsto η atTop (𝓝 0) := squeeze_zero (fun k => (hη k).le) hηε hinv0
  have hclim : Tendsto c atTop (𝓝 0) := squeeze_zero_norm (fun k => (hc k).le) hinv0
  have hplim : Tendsto p atTop (𝓝 p₀) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun k => norm_nonneg _) (fun k => ((hpp k).trans_le (hηε k)).le) hinv0)
  obtain ⟨z', φ₁, hφ₁, hφ₁z⟩ := mid_pigeon (fun k => σ k (z k))
  set ζ : ℕ → ℂ := fun k => Complex.exp (midLc (q k)) with hζdef
  set ρS : ℝ := Real.exp (-(2 * π * S)) with hρSdef
  have hρS : 0 < ρS := Real.exp_pos _
  have hζle : ∀ k, ‖ζ k‖ < 2 * r₂ := fun k => by
    rw [hζdef]; simp only; rw [mid_norm_cyl]; exact hq1 k
  have hζge : ∀ k, ρS ≤ ‖ζ k‖ := fun k => by
    rw [hζdef]; simp only; rw [mid_norm_cyl, hρSdef]
    exact Real.exp_le_exp.2 (by nlinarith [hqS k, Real.pi_pos])
  obtain ⟨ζi, hζimem, φ₂, hφ₂, hζlim⟩ := (isCompact_closedBall (0 : ℂ) (2 * r₂)).tendsto_subseq
    (fun i => (mem_closedBall_zero_iff.2 (hζle (φ₁ i)).le : ζ (φ₁ i) ∈ closedBall 0 (2 * r₂)))
  have hζige : ρS ≤ ‖ζi‖ :=
    ge_of_tendsto ((continuous_norm.tendsto _).comp hζlim) (Eventually.of_forall fun i => hζge _)
  have hζile : ‖ζi‖ ≤ 2 * r₂ := mem_closedBall_zero_iff.1 hζimem
  set d : ℝ := min (ρS / 4) (4 * r₂) with hddef
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  set zc : ℂ := (z' : ℂ) with hzcdef
  set U' : Set ℂ := ball zc (4 * r₂) ∩ {w | ρS / 4 < dist w zc} with hU'def
  set K' : Set ℂ := closedBall zc (4 * r₂) ∩ {w | ρS / 4 ≤ dist w zc} with hK'def
  have hU'o : IsOpen U' :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hK'c : IsCompact K' := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hU'K' : U' ⊆ K' := fun w hw => ⟨ball_subset_closedBall hw.1, le_of_lt (show ρS / 4 < dist w zc from hw.2)⟩
  obtain ⟨hz'ball, hz'sep⟩ := hr₂sep zc z'.2
  have hK'far : ∀ w ∈ K', ∀ x ∈ Γ₀, d ≤ dist w x := by
    intro w hw x hx
    by_cases hxz : x = zc
    · rw [hxz]; exact le_trans (min_le_left _ _) hw.2
    · have h1 := hz'sep x hx hxz
      have h2 := mem_closedBall.1 hw.1
      have h3 := dist_triangle zc w x
      rw [dist_comm zc w] at h3
      exact le_trans (min_le_right _ _) (by linarith)
  have hK'ball : K' ⊆ ball 0 1 := fun w hw =>
    hz'ball (closedBall_subset_closedBall (by linarith) hw.1)
  have hK'Γ₀ : ∀ w ∈ K', w ∉ (Γ₀ : Set ℂ) := fun w hw hx => by
    have := hK'far w hw w hx
    rw [dist_self] at this; linarith
  have hK'Γ : ∀ k, η k ≤ d / 2 → ∀ w ∈ K', ∀ x ∈ Γ k, d / 2 ≤ dist w x := by
    intro k hk w hw x hx
    have h1 := hK'far w hw _ (σ k ⟨x, hx⟩).2
    have h2 := hσ k ⟨x, hx⟩
    have h3 := dist_triangle w x (σ k ⟨x, hx⟩ : ℂ)
    simp only at h2
    linarith
  have hfarK' : ∀ k, η k ≤ d / 2 → ∀ w ∈ K',
      dist (symplCoord H (u k w)) (symplCoord H (u₀ w)) < η k := by
    intro k hk w hw
    refine hfar k w (ball_subset_closedBall (hK'ball hw)) fun x hx => ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · exact le_trans (by linarith) (hK'Γ k hk w hw x hx)
    · exact le_trans (by linarith [min_le_left (ρS / 4) (4 * r₂)]) (hK'far w hw x hx)
  have hK'notΓ : ∀ k, η k ≤ d / 2 → ∀ w ∈ K', w ∉ (Γ k : Set ℂ) := fun k hk w hw hx => by
    have := hK'Γ k hk w hw w hx
    rw [dist_self] at this; linarith
  -- the final subsequence
  have hι₀ : Tendsto (fun i => φ₁ (φ₂ i)) atTop atTop :=
    hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hηlim.comp hι₀).eventually (eventually_le_nhds
    (half_pos hd)))
  set ι : ℕ → ℕ := fun i => φ₁ (φ₂ (i + N)) with hιdef
  have hι : Tendsto ι atTop atTop := hι₀.comp (tendsto_add_atTop_nat N)
  have hsmall : ∀ i, η (ι i) ≤ d / 2 := fun i => hN (i + N) (by omega)
  have hσz : ∀ i, ((σ (ι i) (z (ι i)) : ℂ)) = zc := fun i => by
    rw [hzcdef, ← hφ₁z (φ₂ (i + N))]
  -- C¹ convergence on the annulus
  have hJ0ac := (jtilde_isAlmostComplexOn H hH (J p₀) hJ₀).1
  have hJνac : ∀ i, JHolomorphic.IsAlmostComplexOn (Jtilde H (J (p (ι i)))) {y | y ≠ 0} :=
    fun i => (jtilde_isAlmostComplexOn H hH _ (hcomp _ (hp _))).1
  have hconv := tendstoCInftyLocOn_jtilde_of_tendsto H hH J hsmooth p₀ hJ₀ (fun i => p (ι i))
    (hplim.comp hι)
  have hU'sub : ∀ i, U' ⊆ ball 0 1 \ (Γ (ι i) : Set ℂ) := fun i w hw =>
    ⟨hK'ball (hU'K' hw), hK'notΓ _ (hsmall i) w (hU'K' hw)⟩
  have hu1 : ∀ i, ContDiffOn ℝ 1 (u (ι i)) U' := fun i =>
    ((hu (ι i)).2.1.mono (fun w hw => ⟨ball_subset_closedBall (hU'sub i hw).1,
      (hU'sub i hw).2⟩)).of_le (by simp)
  have huhol : ∀ i, JHolomorphic.IsJHolomorphicOn (Jtilde H (J (p (ι i)))) U' (u (ι i)) :=
    fun i w hw => (hu (ι i)).2.2.2.1 w (hU'sub i hw)
  have hu₀K' : ∀ w ∈ K', w ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun w hw =>
    ⟨ball_subset_closedBall (hK'ball hw), hK'Γ₀ w hw⟩
  have huK' : ∀ i, ∀ w ∈ K', w ∈ closedBall (0 : ℂ) 1 \ (Γ (ι i) : Set ℂ) := fun i w hw =>
    ⟨ball_subset_closedBall (hK'ball hw), hK'notΓ _ (hsmall i) w hw⟩
  have hunifK' : TendstoUniformlyOn (fun i => u (ι i)) u₀ atTop K' :=
    tendstoUniformlyOn_of_dist_symplCoord_lt H hH (J p₀) hJ₀ K' hK'c u₀ (hu₀s.continuousOn.mono hu₀K')
      (fun w hw => hu₀ne w (hu₀K' w hw)) _ (fun i => η (ι i)) (hηlim.comp hι)
      (Eventually.of_forall fun i w hw =>
        ⟨(hu (ι i)).2.2.1 w (huK' i w hw), hfarK' _ (hsmall i) w hw⟩)
  have hu₀U' : ContDiffOn ℝ ∞ u₀ U' := hu₀s.mono fun w hw => hu₀K' w (hU'K' hw)
  obtain ⟨-, -, hC1⟩ := JHolomorphic.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
    (Jtilde H (J p₀)) (fun i => Jtilde H (J (p (ι i)))) {y | y ≠ 0} hJ0ac hJνac hconv U' hU'o
    (fun i => u (ι i)) hu1 huhol u₀ hu₀U'.continuousOn
    (fun w hw => hu₀ne w (hu₀K' w (hU'K' hw))) ((hunifK'.mono hU'K').tendstoLocallyUniformlyOn)
  -- the points
  set wi : ℂ := zc + ζi with hwidef
  have hwiU' : wi ∈ U' := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, hwidef, dist_eq_norm, add_sub_cancel_left]; linarith
    · show ρS / 4 < dist (zc + ζi) zc
      rw [dist_eq_norm, add_sub_cancel_left]; linarith
  have hzlim : Tendsto (fun i => (z (ι i) : ℂ)) atTop (𝓝 zc) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) ((hηlim.comp hι))
    have := hσ (ι i) (z (ι i))
    rw [hσz i] at this
    exact this.le
  have hζlim' : Tendsto (fun i => ζ (ι i)) atTop (𝓝 ζi) :=
    hζlim.comp (tendsto_add_atTop_nat N)
  have helim : Tendsto (fun i => Complex.exp (midLc (c (ι i)))) atTop (𝓝 1) := by
    have h := ((Complex.continuous_exp.comp midLc.continuous).tendsto 0).comp (hclim.comp hι)
    simpa [Function.comp_def] using h
  set w : ℕ → ℂ := fun i => (z (ι i) : ℂ) + ζ (ι i) with hwdef
  set w' : ℕ → ℂ := fun i => zc + ζ (ι i) * Complex.exp (midLc (c (ι i))) with hw'def
  have hwlim : Tendsto w atTop (𝓝 wi) := hzlim.add hζlim'
  have hw'lim : Tendsto w' atTop (𝓝 wi) := by
    have := tendsto_const_nhds (x := zc) |>.add (hζlim'.mul helim)
    simpa [hwidef] using this
  have hwU' : ∀ᶠ i in atTop, w i ∈ U' := hwlim.eventually (hU'o.mem_nhds hwiU')
  have hw'U' : ∀ᶠ i in atTop, w' i ∈ U' := hw'lim.eventually (hU'o.mem_nhds hwiU')
  have hwK' : Tendsto w atTop (𝓝[K'] wi) :=
    tendsto_nhdsWithin_iff.2 ⟨hwlim, hwU'.mono fun i hi => hU'K' hi⟩
  -- values
  have hu₀wi : u₀ wi ≠ 0 := hu₀ne wi (hu₀K' wi (hU'K' hwiU'))
  have hu₀cK' : ContinuousWithinAt u₀ K' wi :=
    (hu₀s.continuousOn.mono hu₀K') wi (hU'K' hwiU')
  have hval : Tendsto (fun i => u (ι i) (w i)) atTop (𝓝 (u₀ wi)) :=
    hunifK'.tendsto_comp hu₀cK' hwK'
  have hscc : ContinuousAt (symplCoord H) (u₀ wi) :=
    hsc.continuousOn.continuousAt (hOopen.mem_nhds hu₀wi)
  have hsc_u₀ : ContDiffOn ℝ ∞ (fun y => symplCoord H (u₀ y)) U' :=
    hsc.comp hu₀U' (fun w hw => hu₀ne w (hu₀K' w (hU'K' hw)))
  have hscu₀c : ContinuousAt (fun y => symplCoord H (u₀ y)) wi :=
    hsc_u₀.continuousOn.continuousAt (hU'o.mem_nhds hwiU')
  have hC0 : Tendsto (fun i => dist (symplCoord H (u (ι i) (w i)))
      (symplCoord H (u₀ (w' i)))) atTop (𝓝 0) := by
    have h1 := (hscc.tendsto).comp hval
    have h2 := (hscu₀c.tendsto).comp hw'lim
    have := h1.dist h2
    simpa using this
  -- derivatives
  have hfdu₀c : ContinuousOn (fderiv ℝ u₀) U' := hu₀U'.continuousOn_fderiv_of_isOpen hU'o (by simp)
  obtain ⟨rr, hrr, hrrsub⟩ := Metric.isOpen_iff.1 hU'o wi hwiU'
  have hcb : closedBall wi (rr / 2) ⊆ U' :=
    (closedBall_subset_ball (by linarith)).trans hrrsub
  have hunifD : TendstoUniformlyOn (fun i => fderiv ℝ (u (ι i))) (fderiv ℝ u₀) atTop
      (closedBall wi (rr / 2)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU'o).1 hC1 _ hcb (isCompact_closedBall _ _)
  have hwcb : Tendsto w atTop (𝓝[closedBall wi (rr / 2)] wi) :=
    tendsto_nhdsWithin_iff.2 ⟨hwlim, hwlim.eventually (closedBall_mem_nhds wi (by linarith))⟩
  have hDu : Tendsto (fun i => fderiv ℝ (u (ι i)) (w i)) atTop (𝓝 (fderiv ℝ u₀ wi)) :=
    hunifD.tendsto_comp ((hfdu₀c wi hwiU').mono hcb) hwcb
  have hDsc : Tendsto (fun i => fderiv ℝ (symplCoord H) (u (ι i) (w i))) atTop
      (𝓝 (fderiv ℝ (symplCoord H) (u₀ wi))) :=
    ((hscfd.continuousAt (hOopen.mem_nhds hu₀wi)).tendsto).comp hval
  have hdu₀wi : DifferentiableAt ℝ u₀ wi :=
    (hu₀U'.differentiableOn (by simp) wi hwiU').differentiableAt (hU'o.mem_nhds hwiU')
  have hAinf : fderiv ℝ (fun y => symplCoord H (u₀ y)) wi =
      (fderiv ℝ (symplCoord H) (u₀ wi)).comp (fderiv ℝ u₀ wi) :=
    ((hscd _ hu₀wi).hasFDerivAt.comp wi hdu₀wi.hasFDerivAt).fderiv
  have hA : Tendsto (fun i => fderiv ℝ (fun y => symplCoord H (u (ι i) y)) (w i)) atTop
      (𝓝 (fderiv ℝ (fun y => symplCoord H (u₀ y)) wi)) := by
    rw [hAinf]
    have hpair := ((continuous_fst.clm_comp continuous_snd).tendsto
      ((fderiv ℝ (symplCoord H) (u₀ wi)), (fderiv ℝ u₀ wi))).comp (hDsc.prodMk_nhds hDu)
    refine hpair.congr' ?_
    filter_upwards [hwU'] with i hi
    have hne : u (ι i) (w i) ≠ 0 := (hu (ι i)).2.2.1 _ (huK' i _ (hU'K' hi))
    have hdu : DifferentiableAt ℝ (u (ι i)) (w i) :=
      ((hu1 i).differentiableOn one_ne_zero _ hi).differentiableAt (hU'o.mem_nhds hi)
    exact (((hscd _ hne).hasFDerivAt.comp (w i) hdu.hasFDerivAt).fderiv).symm
  have hfdsc : ContinuousOn (fderiv ℝ (fun y => symplCoord H (u₀ y))) U' :=
    hsc_u₀.continuousOn_fderiv_of_isOpen hU'o (by simp)
  have hB : Tendsto (fun i => fderiv ℝ (fun y => symplCoord H (u₀ y)) (w' i)) atTop
      (𝓝 (fderiv ℝ (fun y => symplCoord H (u₀ y)) wi)) :=
    ((hfdsc.continuousAt (hU'o.mem_nhds hwiU')).tendsto).comp hw'lim
  have hF := ((mid_continuous_clm_comp (F := ℝ × V 1)).tendsto _).comp (hA.prodMk_nhds hζlim')
  have hG := ((mid_continuous_clm_comp (F := ℝ × V 1)).tendsto _).comp
    (hB.prodMk_nhds (hζlim'.mul helim))
  simp only [mul_one] at hG
  have hD : Tendsto (fun i =>
      ‖(fderiv ℝ (fun y => symplCoord H (u (ι i) y)) (w i)).comp (ζ (ι i) • midLc) -
        (fderiv ℝ (fun y => symplCoord H (u₀ y)) (w' i)).comp
          ((ζ (ι i) * Complex.exp (midLc (c (ι i)))) • midLc)‖) atTop (𝓝 0) := by
    have := (hF.sub hG).norm
    simpa using this
  -- conclusion
  obtain ⟨i, hi1, hi2, hiw, hiw'⟩ := ((hC0.eventually (gt_mem_nhds hε')).and
    ((hD.eventually (gt_mem_nhds hε')).and (hwU'.and hw'U'))).exists
  have hfi := hfail (ι i)
  rw [hσz i] at hfi
  have hdist : dist (endCoord H (u (ι i)) (z (ι i)) (q (ι i)))
      (endCoord H u₀ zc (q (ι i) + c (ι i))) =
      dist (symplCoord H (u (ι i) (w i))) (symplCoord H (u₀ (w' i))) := by
    rw [mid_endCoord_eq, mid_endCoord_eq, midLc_add]
  have hne : u (ι i) (w i) ≠ 0 := (hu (ι i)).2.2.1 _ (huK' i _ (hU'K' hiw))
  have hdu : DifferentiableAt ℝ (u (ι i)) (w i) :=
    ((hu1 i).differentiableOn one_ne_zero _ hiw).differentiableAt (hU'o.mem_nhds hiw)
  have hd1 : DifferentiableAt ℝ (fun y => symplCoord H (u (ι i) y)) (w i) :=
    (hscd _ hne).comp (w i) hdu
  have hd2 : DifferentiableAt ℝ (fun y => symplCoord H (u₀ y)) (w' i) :=
    (hsc_u₀.differentiableOn (by simp) _ hiw').differentiableAt (hU'o.mem_nhds hiw')
  have hfd1 : fderiv ℝ (endCoord H (u (ι i)) (z (ι i))) (q (ι i)) =
      (fderiv ℝ (fun y => symplCoord H (u (ι i) y)) (w i)).comp (ζ (ι i) • midLc) :=
    mid_fderiv_endCoord H (u (ι i)) (z (ι i)) (q (ι i)) hd1
  have hfd2 : fderiv ℝ (fun q' => endCoord H u₀ zc (q' + c (ι i))) (q (ι i)) =
      (fderiv ℝ (fun y => symplCoord H (u₀ y)) (w' i)).comp
        ((ζ (ι i) * Complex.exp (midLc (c (ι i)))) • midLc) := by
    rw [fderiv_comp_add_right]
    have hw'eq : w' i = zc + Complex.exp (midLc (q (ι i) + c (ι i))) := by rw [midLc_add]
    have hζeq : ζ (ι i) * Complex.exp (midLc (c (ι i))) =
        Complex.exp (midLc (q (ι i) + c (ι i))) := (midLc_add _ _).symm
    rw [hw'eq, hζeq]
    rw [hw'eq] at hd2
    exact mid_fderiv_endCoord H u₀ zc _ hd2
  rw [hdist] at hfi
  have := hfi hi1.le
  rw [hfd1, hfd2] at this
  linarith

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
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ S : ℝ, ∀ ε' : ℝ, 0 < ε' → ∃ κ : ℝ, 0 < κ ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < η → ∀ σ : Γ ≃ Γ₀, (∀ z : Γ, dist (z : ℂ) (σ z : ℂ) < η) →
          (∀ z : Γ, ∀ τ t : ℝ, Real.exp (-(2 * π * τ)) < 2 * η →
              dist (aCoord H (u (cylEndAt z τ t)), proj H (u (cylEndAt z τ t)))
                (aCoord H (u₀ (cylEndAt (σ z) τ t)), proj H (u₀ (cylEndAt (σ z) τ t))) < η) →
          (∀ z ∈ closedBall (0 : ℂ) 1, (∀ w ∈ Γ ∪ Γ₀, η ≤ dist z w) →
            dist (aCoord H (u z), proj H (u z)) (aCoord H (u₀ z), proj H (u₀ z)) < η) →
          ∀ z : Γ, ∀ c : ℝ × ℝ, ‖c‖ < κ → ∀ q : ℝ × ℝ,
            Real.exp (-(2 * Real.pi * q.1)) < 2 * r₂ → q.1 ≤ S →
            dist (endCoord H u z q) (endCoord H u₀ (σ z) (q + c)) ≤ ε' ∧
              ‖fderiv ℝ (endCoord H u z) q - fderiv ℝ (fun q' => endCoord H u₀ (σ z) (q' + c)) q‖ ≤
                ε' :=
  endCoord_close_compactRange_of_close_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
