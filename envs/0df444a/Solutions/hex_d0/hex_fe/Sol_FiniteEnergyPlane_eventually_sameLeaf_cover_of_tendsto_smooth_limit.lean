-- Prove2me | solution 1 for FiniteEnergyPlane.eventually_sameLeaf_cover_of_tendsto_smooth_limit
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T15:38:35.851878+00:00
-- url     : https://prove2.me/submissions/ca1f397f-a4c4-474b-ba35-8331d7f7a25b

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_05.hex_16.Thm_FiniteEnergyPlane_exists_leafExitMap
import Theorems.hex_a4.hex_7d.Thm_FiniteEnergyPlane_exists_transverse_boundary_curve
import Theorems.hex_cb.hex_d3.Thm_FiniteEnergyPlane_energyDensity_nonneg_of_isJHolomorphicOn
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_20.hex_91.Thm_FiniteEnergyPlane_integral_omega0_polarSector_le
import Theorems.hex_e3.hex_40.Thm_FiniteEnergyPlane_abs_integral_liouville_le_mul_leafAngle



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Covering step: a continuous `L` on `[a, b]` whose total change is at least `1 - δ` hits every
value of `[θ, θ + (1 - δ)]`, `θ = min (L a) (L b)`. -/
theorem gbb3_cover (L : ℝ → ℝ) (a b δ : ℝ) (hab : a ≤ b) (hL : ContinuousOn L (Icc a b))
    (hm : 1 - δ ≤ |L b - L a|) :
    ∀ s' ∈ Icc (0 : ℝ) (1 - δ), ∃ t ∈ Icc a b, L t = min (L a) (L b) + s' := by
  intro s' hs'
  have hmem : min (L a) (L b) + s' ∈ uIcc (L a) (L b) := by
    rw [mem_uIcc]
    rcases le_total (L a) (L b) with h | h
    · left
      rw [min_eq_left h]
      rw [abs_of_nonneg (by linarith)] at hm
      constructor <;> linarith [hs'.1, hs'.2]
    · right
      rw [min_eq_right h]
      rw [abs_of_nonpos (by linarith)] at hm
      constructor <;> linarith [hs'.1, hs'.2]
  have := intermediate_value_uIcc (a := a) (b := b) (f := L) (by rwa [uIcc_of_le hab]) hmem
  obtain ⟨t, ht, hLt⟩ := this
  exact ⟨t, by rwa [uIcc_of_le hab] at ht, hLt⟩

/-- Chord estimate on the unit circle: points of the circle at chordal distance `< 4η` have angles
within `η` of an integer. -/
theorem gbb3_chord (x y η : ℝ) (hη : 0 < η)
    (h : ‖ccwLoop 1 x - ccwLoop 1 y‖ < 4 * η) : ∃ n : ℤ, |x - y - n| < η := by
  refine ⟨round (x - y), ?_⟩
  set f := x - y - round (x - y) with hf
  have hf2 : |f| ≤ 1 / 2 := abs_sub_round _
  have hnorm : ‖ccwLoop 1 x - ccwLoop 1 y‖ = ‖2 * Real.sin ((2 * π * f) / 2)‖ := by
    rw [← Complex.norm_exp_I_mul_ofReal_sub_one]
    have hy : ‖ccwLoop 1 y‖ = 1 := by
      rw [ccwLoop, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
    have hxy : ccwLoop 1 x = ccwLoop 1 y * Complex.exp (Complex.I * ((2 * π * f : ℝ) : ℂ)) := by
      simp only [ccwLoop, Complex.ofReal_one, one_mul, ← Complex.exp_add]
      have : x = y + f + round (x - y) := by rw [hf]; ring
      rw [this]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨round (x - y), ?_⟩
      push_cast; ring
    rw [hxy, ← mul_sub_one, norm_mul, hy, one_mul]
  have hsin : 4 * |f| ≤ ‖2 * Real.sin ((2 * π * f) / 2)‖ := by
    rw [show (2 * π * f) / 2 = π * f by ring, Real.norm_eq_abs, abs_mul, abs_two]
    have hpf : |π * f| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have key : 2 / π * |π * f| ≤ |Real.sin (π * f)| := by
      rcases le_total 0 (π * f) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [abs_of_nonneg h0 ▸ hpf, Real.pi_pos]))]
        exact Real.mul_le_sin h0 (by rw [abs_of_nonneg h0] at hpf; exact hpf)
      · have h0' : 0 ≤ -(π * f) := by linarith
        rw [abs_of_nonpos h0, abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi h0'
            (by rw [abs_of_nonpos h0] at hpf; linarith [Real.pi_pos])
          rw [Real.sin_neg] at this; linarith)]
        have := Real.mul_le_sin h0' (by rw [abs_of_nonpos h0] at hpf; exact hpf)
        rw [Real.sin_neg] at this; linarith
    have hpi : 2 / π * |π * f| = 2 * |f| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; field_simp
    nlinarith
  have : 4 * |f| < 4 * η := lt_of_le_of_lt hsin (hnorm ▸ h)
  linarith

/-- Points of a compact set on which `e` is injective converge when their images do. -/
theorem gbb3_tendsto_of_injOn {ι : Type*} (e : ℂ → V 1) (hec : Continuous e) (K : Set ℂ)
    (hK : IsCompact K) (heK : InjOn e K) (l : Filter ι) (x : ι → ℂ) (q : ℂ) (hx : ∀ i, x i ∈ K)
    (hq : q ∈ K) (h : Tendsto (fun i => e (x i)) l (𝓝 (e q))) : Tendsto x l (𝓝 q) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set f : K → V 1 := fun p => e p with hfdef
  have hf : Continuous f := hec.comp continuous_subtype_val
  have hinj : Function.Injective f := fun a b hab => Subtype.ext (heK a.2 b.2 hab)
  have emb := (hf.isClosedEmbedding hinj).isEmbedding
  set X : ι → K := fun i => ⟨x i, hx i⟩
  have hX : Tendsto X l (𝓝 ⟨q, hq⟩) := (emb.tendsto_nhds_iff (f := X) (y := ⟨q, hq⟩)).2 h
  exact (continuous_subtype_val.tendsto _).comp hX

/-- `ccwLoop 1` is `2π`-Lipschitz. -/
theorem gbb3_ccwLoop_dist (x y : ℝ) : ‖ccwLoop 1 x - ccwLoop 1 y‖ ≤ 2 * π * |x - y| := by
  have hy : ‖ccwLoop 1 y‖ = 1 := by
    rw [ccwLoop, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hxy : ccwLoop 1 x = ccwLoop 1 y * Complex.exp (Complex.I * ((2 * π * (x - y) : ℝ) : ℂ)) := by
    simp only [ccwLoop, Complex.ofReal_one, one_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hxy, ← mul_sub_one, norm_mul, hy, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem gbb3_ccwLoop_ne (x y : ℝ) (h0 : 0 < |x - y|) (h1 : |x - y| < 1) :
    ccwLoop 1 x ≠ ccwLoop 1 y := by
  intro h
  simp only [ccwLoop, Complex.ofReal_one, one_mul] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hre : (2 * π * x : ℝ) = 2 * π * y + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hxy : x - y = n := by
    have hpi : (0 : ℝ) < 2 * π := by positivity
    field_simp at hre; nlinarith [hre]
  rw [hxy] at h0 h1
  have hn0 : n ≠ 0 := by rintro rfl; simp at h0
  have : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  linarith

/-- A continuous map into the unit circle has a continuous angle. -/
theorem gbb3_lift (f : ℝ → ℂ) (hf : Continuous f) (h1 : ∀ t, ‖f t‖ = 1) :
    ∃ L : ℝ → ℝ, Continuous L ∧ ∀ t, f t = ccwLoop 1 (L t) := by
  have hm : ∀ t, f t ∈ Submonoid.unitSphere ℂ := fun t => mem_sphere_zero_iff_norm.2 (h1 t)
  let g : C(ℝ, Circle) := ⟨fun t => ⟨f t, hm t⟩, hf.subtype_mk _⟩
  have he : Circle.exp (Complex.arg (f 0)) = g 0 := by
    apply Subtype.ext
    change Complex.exp ((Complex.arg (f 0) : ℂ) * Complex.I) = f 0
    have := Complex.norm_mul_exp_arg_mul_I (f 0)
    rw [h1 0, Complex.ofReal_one, one_mul] at this
    exact this
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 (Complex.arg (f 0)) he
  refine ⟨fun t => F t / (2 * π), F.continuous.div_const _, fun t => ?_⟩
  have h := congrArg (fun x : Circle => (x : ℂ)) (congrFun hF t)
  change Complex.exp ((F t : ℂ) * Complex.I) = f t at h
  rw [← h]
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  congr 2
  push_cast
  field_simp

/-- `C⁰` part of `C^∞_loc` convergence on a compact set. -/
theorem gbb3_unif0 {D N : Set ℂ} {u : ℕ → ℂ → V 1} {v : ℂ → V 1}
    (h : TendstoCInftyLocWithin u v D N) (Kc : Set ℂ) (hKc : Kc ⊆ D \ N) (hc : IsCompact Kc) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ Kc, ‖u k z - v z‖ < ε := by
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h Kc hKc hc 0) ε hε] with k hk z hz
  have h1 := hk z hz
  rw [dist_eq_norm, iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp] at h1
  simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h1
  rwa [norm_sub_rev]

/-- `C¹` part of `C^∞_loc` convergence on a compact set. -/
theorem gbb3_unif1 {D N : Set ℂ} {u : ℕ → ℂ → V 1} {v : ℂ → V 1}
    (h : TendstoCInftyLocWithin u v D N) (hU : UniqueDiffOn ℝ D) (Kc : Set ℂ) (hKc : Kc ⊆ D \ N)
    (hc : IsCompact Kc) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ Kc, ‖fderivWithin ℝ (u k) D z‖ ≤ ‖fderivWithin ℝ v D z‖ + ε := by
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h Kc hKc hc 1) ε hε] with k hk z hz
  have h1 := hk z hz
  have hzD : z ∈ D := (hKc hz).1
  rw [← norm_iteratedFDerivWithin_one _ (hU z hzD), ← norm_iteratedFDerivWithin_one _ (hU z hzD)]
  rw [dist_eq_norm] at h1
  set a := iteratedFDerivWithin ℝ 1 v D z
  set b := iteratedFDerivWithin ℝ 1 (u k) D z
  have : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    calc ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
  linarith

theorem gbb3_proj_of_mem {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (x : V n) (hx : H x = 1) : proj H x = x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 x hx0
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • x) = 1 := ⟨r, hr0, hr1⟩
  have h1 : scaleToS H x = 1 := by
    unfold scaleToS
    rw [dif_pos e1]
    have := hru _ (Classical.choose_spec e1)
    have h1' := hru 1 ⟨one_pos, by rw [one_smul]; exact hx⟩
    rw [this, h1']
  simp [proj, h1]

theorem gbb3_ccwLoop_eq_mul (R t : ℝ) : ccwLoop R t = R * ccwLoop 1 t := by
  simp [ccwLoop]

theorem gbb3_norm_ccwLoop (R t : ℝ) : ‖ccwLoop R t‖ = |R| := by
  rw [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

set_option maxHeartbeats 2000000 in
theorem eventually_sameLeaf_cover_of_tendsto_smooth_limit_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ γ : ℝ) (hγ : 0 < γ)
    (hconc : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (u k))
    (r : ℝ) (hr : 0 < r) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}))
    (hv₀ : ∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v)
    (hE : energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K)
    (hlim : TendstoCInftyLocWithin u v (closedBall 0 1)
      ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀}))
    (s : ℝ) (hs : 0 < s) (hsr : s < r) (w : ℂ → V 1)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ closedBall (ccwLoop 1 t₀) s))
    (hwv : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall (ccwLoop 1 t₀) s, z ≠ ccwLoop 1 t₀ → w z = v z) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s' ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s')) := by
  classical
  set zs := ccwLoop 1 t₀ with hzs
  obtain ⟨⟨ρ, hemb, hnice⟩, -, hS, hL, -, -⟩ := id he
  obtain ⟨hz₀, hzero, -⟩ := hnice
  have hρ1 : 1 < ρ := hemb.2.1
  have hBρ : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ1
  have hKρ : K ⊆ ball 0 ρ := hK₁.trans hBρ
  have hV : charField e z₀ = 0 := (hzero z₀ (hBρ (ball_subset_closedBall hz₀))).2 rfl
  have hKz : ∀ z ∈ K, z ≠ z₀ := fun z hz h => hK₀ (h ▸ hz)
  have hKD : K ⊆ closedBall (0 : ℂ) 1 \ {z₀} := fun z hz => ⟨hK₁ hz, hKz z hz⟩
  have hecont : Continuous e := hemb.1.continuous
  have heinjK : InjOn e K := hemb.2.2.2.1.mono hKρ
  -- the leaf exit map
  obtain ⟨E, hEc, hEs, hEid, hEleaf, -⟩ := exists_leafExitMap e hemb.1 z₀ hz₀ hV hL hS
  -- the leaf-angle bound on `K`
  obtain ⟨CK, hCK⟩ := abs_integral_liouville_le_mul_leafAngle e hemb.1 z₀ hz₀ hV hL hS E hEid
    hEleaf K hK hK₁ hK₀
  set C' := max CK 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the boundary curves are `C¹` and transverse
  have hcB : ∀ k, ContDiff ℝ 1 (c k) ∧
      ∀ t, liouville (e (c k t)) (fderiv ℝ e (c k t) (deriv (c k) t)) ≠ 0 := by
    intro k
    obtain ⟨⟨-, hsm, hne, hhol', -, -⟩, -⟩ := hu k
    simp only [Finset.coe_empty, diff_empty] at hsm hne hhol'
    have hbK : ∀ z ∈ sphere (0 : ℂ) 1, u k z ∈ e '' K := by
      intro z hz
      refine ⟨c k (Complex.arg z / (2 * π)), ((hc k).1 _).1, ?_⟩
      rw [← ((hc k).1 _).2]
      congr 1
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
      conv_rhs => rw [← h]
      simp only [ccwLoop, Complex.ofReal_one, one_mul]
      congr 1; push_cast; field_simp
    have hnc : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, u k z₁ ≠ u k z₂ := by
      refine ⟨0, by simp, 1 / 2, by simp [mem_ball_zero_iff]; norm_num, fun h => ?_⟩
      have := (hu k).2.1 (by simp) (by simp [mem_closedBall_zero_iff]; norm_num) h
      norm_num at this
    obtain ⟨C, hC1, -, -, -, hpos, huniq⟩ := exists_transverse_boundary_curve H hH J hJ e ρ hemb K
      hK hKρ (u k) hsm hne hhol' hbK hnc
    have : c k = C := huniq (c k) fun s => (hc k).1 s
    rw [this]; exact ⟨hC1, fun t => (hpos t).ne'⟩
  have hcK : ∀ k t, c k t ∈ K := fun k t => ((hc k).1 t).1
  -- SameLeaf with the exit point
  have hleafE : ∀ z ∈ K, SameLeaf e z (E z) := by
    intro z hz
    obtain ⟨σ, b, hb0, hσ0, -, hσd, hσin, hσb⟩ := hL z (hK₁ hz) (hKz z hz)
    have hSL : SameLeaf e z (σ b) := by
      refine ⟨σ, 0, b, hσ0, rfl, fun τ hτ => ?_⟩
      rw [uIcc_of_le hb0] at hτ ⊢
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hτ.2 with h | h
        · rw [h]; exact sphere_subset_closedBall hσb
        · exact ball_subset_closedBall (hσin τ h)
      · exact (hσd τ hτ.2).mono Icc_subset_Iic_self
    have : E z = σ b := by
      rw [hEleaf z (σ b) (hK₁ hz) (hKz z hz) hSL, hEid _ hσb]
    rw [this]; exact hSL
  -- continuous lifts of `E ∘ c k`
  have hlift : ∀ k, ∃ Lk : ℝ → ℝ, Continuous Lk ∧ ∀ t, E (c k t) = ccwLoop 1 (Lk t) := by
    intro k
    exact gbb3_lift (fun t => E (c k t))
      (hEc.comp_continuous (hcB k).1.continuous fun t => hKD (hcK k t))
      (fun t => mem_sphere_zero_iff_norm.1 (hEs _ (hK₁ (hcK k t)) (hKz _ (hcK k t))))
  -- reduce to small `δ`
  suffices key : ∀ δ > 0, δ ≤ 1 / 4 → ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s' ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s')) by
    intro δ hδ
    have hδ' : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
    filter_upwards [key _ hδ' (min_le_right _ _)] with k ⟨θ, hθ⟩
    refine ⟨θ, fun s' hs' => ?_⟩
    obtain ⟨t, ht, hst⟩ := hθ s' ⟨hs'.1, hs'.2.trans (by linarith [min_le_left δ (1 / 4)])⟩
    exact ⟨t, ⟨by linarith [ht.1, min_le_left δ (1 / 4)], by linarith [ht.2, min_le_left δ (1 / 4)]⟩,
      hst⟩
  intro δ hδ hδ4
  -- the dichotomy threshold
  set η := min δ (γ / (4 * C')) with hηdef
  have hη : 0 < η := lt_min hδ (by positivity)
  -- KEY ANALYTIC STEP: a radius `τ` and eventually the leaf angle is not small
  have hbig : ∃ τ, 0 < τ ∧ τ < δ ∧ ∀ᶠ k in atTop, ∀ Lk : ℝ → ℝ, Continuous Lk →
      (∀ t, E (c k t) = ccwLoop 1 (Lk t)) → 1 - δ ≤ |Lk (t₀ + τ) - Lk (t₀ - τ)| := by
    have huc : ∀ k t, u k (ccwLoop 1 t) = e (c k t) := fun k t => ((hc k).1 t).2
    have hpn : ∀ t, ‖ccwLoop 1 t‖ = 1 := fun t => by rw [gbb3_norm_ccwLoop, abs_one]
    have hpc : Continuous (ccwLoop 1) := by unfold ccwLoop; fun_prop
    have hdz : ∀ t, ‖ccwLoop 1 t - zs‖ ≤ 2 * π * |t - t₀| := fun t => gbb3_ccwLoop_dist t t₀
    have hpi : 0 < π := Real.pi_pos
    set τ₀ := min (1 / 2) (s / (8 * π)) with hτ₀def
    have hτ₀ : 0 < τ₀ := lt_min (by norm_num) (by positivity)
    have hτ₀h : τ₀ ≤ 1 / 2 := min_le_left _ _
    have hτ₀s : 2 * π * τ₀ ≤ s / 4 := by
      have : τ₀ ≤ s / (8 * π) := min_le_right _ _
      calc 2 * π * τ₀ ≤ 2 * π * (s / (8 * π)) := by gcongr
        _ = s / 4 := by field_simp; ring
    have hnear : ∀ t, |t - t₀| < τ₀ → ‖ccwLoop 1 t - zs‖ < s / 2 := fun t ht => by
      have h1 := hdz t
      have h2 : 2 * π * |t - t₀| < 2 * π * τ₀ := by gcongr
      linarith
    have hne : ∀ t, 0 < |t - t₀| → |t - t₀| < τ₀ → ccwLoop 1 t ≠ zs := fun t h0 h1 =>
      gbb3_ccwLoop_ne t t₀ h0 (by linarith)
    set X := closedBall (0 : ℂ) 1 ∩ closedBall zs s with hXdef
    have hXc : IsCompact X := (isCompact_closedBall _ _).inter_right isClosed_closedBall
    have hzsX : zs ∈ X := ⟨mem_closedBall_zero_iff.2 (hpn t₀).le, mem_closedBall_self hs.le⟩
    have hXr : ∀ z ∈ X, z ≠ zs → z ∈ (closedBall 0 1 ∩ ball zs r) \ {zs} := fun z hz hne' =>
      ⟨⟨hz.1, mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz.2) hsr)⟩, hne'⟩
    have hpX : ∀ t, |t - t₀| < τ₀ → ccwLoop 1 t ∈ X := fun t ht =>
      ⟨mem_closedBall_zero_iff.2 (hpn t).le,
        mem_closedBall.2 (by rw [dist_eq_norm]; linarith [hnear t ht])⟩
    have hwvb : ∀ t, 0 < |t - t₀| → |t - t₀| < τ₀ → w (ccwLoop 1 t) ∈ e '' K := by
      intro t h0 h1
      rw [hwv _ (hpX t h1) (hne t h0 h1)]
      exact hb _ ⟨mem_sphere_zero_iff_norm.2 (hpn t),
        mem_ball.2 (by rw [dist_eq_norm]; linarith [hnear t h1])⟩ (hne t h0 h1)
    have hev0 : ∀ᶠ t in 𝓝[≠] t₀, 0 < |t - t₀| ∧ |t - t₀| < τ₀ := by
      have h1 : ∀ᶠ t in 𝓝[≠] t₀, |t - t₀| < τ₀ :=
        nhdsWithin_le_nhds (by
          filter_upwards [Metric.ball_mem_nhds t₀ hτ₀] with t ht
          rwa [mem_ball, Real.dist_eq] at ht)
      filter_upwards [h1, self_mem_nhdsWithin] with t ht ht'
      exact ⟨abs_pos.2 (sub_ne_zero.2 ht'), ht⟩
    have hwT : Tendsto (fun t => w (ccwLoop 1 t)) (𝓝[≠] t₀) (𝓝 (w zs)) := by
      have hpT : Tendsto (ccwLoop 1) (𝓝[≠] t₀) (𝓝[X] zs) :=
        tendsto_nhdsWithin_iff.2 ⟨(hpc.tendsto t₀).mono_left nhdsWithin_le_nhds,
          hev0.mono fun t ht => hpX t ht.2⟩
      exact (hw.continuousOn zs hzsX).tendsto.comp hpT
    obtain ⟨qs, hqsK, hqs⟩ : w zs ∈ e '' K :=
      (hK.image hecont).isClosed.mem_of_tendsto hwT (hev0.mono fun t ht => hwvb t ht.1 ht.2)
    set Q : ℝ → ℂ := fun t => if h : w (ccwLoop 1 t) ∈ e '' K then h.choose else qs with hQdef
    have hQK : ∀ t, Q t ∈ K := fun t => by
      simp only [hQdef]; split_ifs with h
      exacts [h.choose_spec.1, hqsK]
    have hQe : ∀ t, w (ccwLoop 1 t) ∈ e '' K → e (Q t) = w (ccwLoop 1 t) := fun t h => by
      simp only [hQdef, dif_pos h]; exact h.choose_spec.2
    have hQT : Tendsto Q (𝓝[≠] t₀) (𝓝 qs) := by
      refine gbb3_tendsto_of_injOn e hecont K hK heinjK _ Q qs hQK hqsK ?_
      rw [hqs]
      refine hwT.congr' ?_
      filter_upwards [hev0] with t ht
      exact (hQe t (hwvb t ht.1 ht.2)).symm
    have hEQ : Tendsto (fun t => E (Q t)) (𝓝[≠] t₀) (𝓝 (E qs)) :=
      (hEc qs (hKD hqsK)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hQT, Eventually.of_forall fun t => hKD (hQK t)⟩)
    have hpt : ∀ t, 0 < |t - t₀| → |t - t₀| < τ₀ →
        Tendsto (fun k => E (c k t)) atTop (𝓝 (E (Q t))) := by
      intro t h0 h1
      have hmem : ({ccwLoop 1 t} : Set ℂ) ⊆ closedBall 0 1 \ ((ball zs r)ᶜ ∪ {zs}) := by
        intro z hz
        rw [mem_singleton_iff] at hz; subst hz
        obtain ⟨⟨h2, h3⟩, h4⟩ := hXr _ (hpX t h1) (hne t h0 h1)
        refine ⟨h2, ?_⟩
        rintro (h5 | h5)
        · exact h5 h3
        · exact h4 h5
      have hu0 : Tendsto (fun k => u k (ccwLoop 1 t)) atTop (𝓝 (v (ccwLoop 1 t))) := by
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [gbb3_unif0 hlim _ hmem isCompact_singleton ε hε] with k hk
        rw [dist_eq_norm]; exact hk _ rfl
      have hcT : Tendsto (fun k => c k t) atTop (𝓝 (Q t)) := by
        refine gbb3_tendsto_of_injOn e hecont K hK heinjK _ _ _ (fun k => hcK k t) (hQK t) ?_
        rw [hQe t (hwvb t h0 h1), hwv _ (hpX t h1) (hne t h0 h1)]
        simpa only [huc] using hu0
      exact (hEc _ (hKD (hQK t))).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hcT, Eventually.of_forall fun k => hKD (hcK k t)⟩)
    obtain ⟨τ₁, hτ₁, hτ₁E⟩ := Metric.tendsto_nhdsWithin_nhds.1 hEQ η hη
    -- bounds on `w` and on the projection near the image of `w`
    have hw0 : ∀ z ∈ X, w z ≠ 0 := by
      intro z hz
      by_cases hz' : z = zs
      · rw [hz', ← hqs]
        intro h0
        have hS1 : H (e qs) = 1 := hemb.2.2.1 (hKρ hqsK)
        rw [h0] at hS1
        have := hH.2.2 0 hS1
        simp at this
      · rw [hwv z hz hz']; exact hv₀ z (hXr z hz hz')
    set Y := w '' X with hYdef
    have hYc : IsCompact Y := hXc.image_of_continuousOn hw.continuousOn
    obtain ⟨y₀, hy₀Y, hy₀min⟩ := hYc.exists_isMinOn ⟨w zs, mem_image_of_mem w hzsX⟩
      continuous_norm.continuousOn
    set m₀ := ‖y₀‖ with hm₀def
    have hm₀ : 0 < m₀ := by
      obtain ⟨z, hz, hzy⟩ := hy₀Y
      rw [hm₀def, ← hzy]; exact norm_pos_iff.2 (hw0 z hz)
    set Y' := cthickening (m₀ / 2) Y with hY'def
    have hY'c : IsCompact Y' := hYc.cthickening
    have hY'eq : Y' = ⋃ y ∈ Y, closedBall y (m₀ / 2) :=
      hYc.cthickening_eq_biUnion_closedBall (by positivity)
    have hY'0 : ∀ y ∈ Y', y ≠ 0 := by
      intro y hy
      rw [hY'eq] at hy
      simp only [mem_iUnion] at hy
      obtain ⟨y₁, hy₁, hyy⟩ := hy
      have h1 : m₀ ≤ ‖y₁‖ := isMinOn_iff.1 hy₀min y₁ hy₁
      have h2 : ‖y - y₁‖ ≤ m₀ / 2 := by rw [← dist_eq_norm]; exact mem_closedBall.1 hyy
      intro h; rw [h, zero_sub, norm_neg] at h2; linarith
    have hpd : ∀ y ∈ Y', ContDiffAt ℝ ∞ (proj H) y := fun y hy =>
      (contDiffAt_aCoord_proj H hH y (hY'0 y hy)).2
    obtain ⟨Bp, hBp⟩ := hY'c.exists_bound_of_continuousOn (f := proj H)
      (fun y hy => (hpd y hy).continuousAt.continuousWithinAt)
    obtain ⟨Cp, hCp⟩ := hY'c.exists_bound_of_continuousOn (f := fderiv ℝ (proj H))
      (fun y hy => ((hpd y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
    have hXU : UniqueDiffOn ℝ X := by
      refine uniqueDiffOn_convex ((convex_closedBall _ _).inter (convex_closedBall _ _)) ?_
      set a := min s 1 with ha
      have ha0 : 0 < a := lt_min hs one_pos
      have ha1 : a ≤ 1 := min_le_right _ _
      have has : a ≤ s := min_le_left _ _
      have hzs1 : ‖zs‖ = 1 := hpn t₀
      refine ⟨((1 - a / 2 : ℝ) : ℂ) * zs, ?_⟩
      rw [interior_inter, interior_closedBall _ one_ne_zero, interior_closedBall _ hs.ne']
      refine ⟨mem_ball_zero_iff.2 ?_, mem_ball.2 ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hzs1]
        linarith
      · rw [dist_eq_norm, show ((1 - a / 2 : ℝ) : ℂ) * zs - zs = ((-(a / 2) : ℝ) : ℂ) * zs by
          push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by linarith), hzs1]
        linarith
    obtain ⟨Mw, hMw⟩ := hXc.exists_bound_of_continuousOn
      (hw.continuousOn_fderivWithin hXU (by simp))
    have hDU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
      uniqueDiffOn_convex (convex_closedBall _ _)
        (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
    -- choice of the radii
    set B := max Bp 0 with hBdef
    set Mt := max Cp 0 * (max Mw 0 + 1) with hMtdef
    have hB0 : 0 ≤ B := le_max_right _ _
    have hMt0 : 0 ≤ Mt := by positivity
    set Λ := 4 * B * Mt + 1 with hΛdef
    have hΛ : 0 < Λ := by positivity
    set τ := min (min (τ₀ / 2) (τ₁ / 2)) (min (δ / 2) (γ / (32 * π * Λ))) with hτdef
    have hτ : 0 < τ := lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))
    have hττ₀ : τ ≤ τ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hττ₁ : τ ≤ τ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hτδ : τ ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hτγ : τ ≤ γ / (32 * π * Λ) := (min_le_right _ _).trans (min_le_right _ _)
    set h := min (min (1 / 2) (s / 4)) (γ / (16 * Λ)) with hhdef
    have hh : 0 < h := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
    have hh2 : h ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hhs : h ≤ s / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hhγ : h ≤ γ / (16 * Λ) := min_le_right _ _
    set δ' := min h τ with hδ'def
    have hδ' : 0 < δ' := lt_min hh hτ
    refine ⟨τ, hτ, by linarith, ?_⟩
    set a := t₀ - τ with hadef
    set b := t₀ + τ with hbdef
    have hab : a < b := by linarith
    -- points of the closed sector
    have hsec : ∀ ρ' θ, ρ' ∈ Icc (1 - h) 1 → |θ - t₀| ≤ τ →
        ccwLoop ρ' θ ∈ closedBall (0 : ℂ) 1 ∧ ‖ccwLoop ρ' θ - zs‖ < s / 2 := by
      intro ρ' θ hρ' hθ
      have hρ0 : 0 ≤ ρ' := by linarith [hρ'.1]
      refine ⟨mem_closedBall_zero_iff.2 (by rw [gbb3_norm_ccwLoop, abs_of_nonneg hρ0]; exact hρ'.2),
        ?_⟩
      have h1 : ‖ccwLoop ρ' θ - ccwLoop 1 θ‖ ≤ h := by
        rw [gbb3_ccwLoop_eq_mul ρ' θ, ← one_mul (ccwLoop 1 θ), ← mul_assoc, mul_one, ← sub_mul,
          norm_mul, hpn, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (by linarith [hρ'.2])]
        linarith [hρ'.1]
      have h2 : ‖ccwLoop 1 θ - zs‖ ≤ 2 * π * τ := (hdz θ).trans (by gcongr)
      have h3 : 2 * π * τ ≤ s / 8 := by
        have : 2 * π * τ ≤ 2 * π * (τ₀ / 2) := by gcongr
        linarith
      calc ‖ccwLoop ρ' θ - zs‖ ≤ ‖ccwLoop ρ' θ - ccwLoop 1 θ‖ + ‖ccwLoop 1 θ - zs‖ := by
            rw [← sub_add_sub_cancel _ (ccwLoop 1 θ) zs]; exact norm_add_le _ _
        _ < s / 2 := by linarith
    -- the rest `σ` of the boundary of the sector
    set σ : Set ℂ := (fun θ => ccwLoop (1 - h) θ) '' Icc a b ∪
      (fun ρ' => ccwLoop ρ' a) '' Icc (1 - h) 1 ∪ (fun ρ' => ccwLoop ρ' b) '' Icc (1 - h) 1
      with hσdef
    have hσc : IsCompact σ := by
      refine ((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)).union
        (isCompact_Icc.image ?_) <;> (unfold ccwLoop; fun_prop)
    have hσsec : ∀ z ∈ σ, ∃ ρ' θ, ρ' ∈ Icc (1 - h) 1 ∧ |θ - t₀| ≤ τ ∧ z = ccwLoop ρ' θ ∧
        (ρ' < 1 ∨ |θ - t₀| = τ) := by
      rintro z ((⟨θ, hθ, rfl⟩ | ⟨ρ', hρ', rfl⟩) | ⟨ρ', hρ', rfl⟩)
      · refine ⟨1 - h, θ, ⟨le_rfl, by linarith⟩, ?_, rfl, Or.inl (by linarith)⟩
        rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
      · refine ⟨ρ', a, hρ', ?_, rfl, Or.inr ?_⟩ <;>
          · rw [hadef, show t₀ - τ - t₀ = -τ by ring, abs_neg, abs_of_pos hτ]
      · refine ⟨ρ', b, hρ', ?_, rfl, Or.inr ?_⟩ <;>
          · rw [hbdef, show t₀ + τ - t₀ = τ by ring, abs_of_pos hτ]
    have hσX : ∀ z ∈ σ, z ∈ X ∧ z ∈ ball zs s ∧ z ≠ zs := by
      intro z hz
      obtain ⟨ρ', θ, hρ', hθ, rfl, hor⟩ := hσsec z hz
      obtain ⟨h1, h2⟩ := hsec ρ' θ hρ' hθ
      refine ⟨⟨h1, mem_closedBall.2 (by rw [dist_eq_norm]; linarith)⟩,
        mem_ball.2 (by rw [dist_eq_norm]; linarith), fun heq => ?_⟩
      rcases hor with hlt | hτeq
      · have := congrArg norm heq
        rw [gbb3_norm_ccwLoop, hpn, abs_of_nonneg (by linarith [hρ'.1])] at this
        linarith
      · have hn1 := congrArg norm heq
        rw [gbb3_norm_ccwLoop, hpn, abs_of_nonneg (by linarith [hρ'.1])] at hn1
        rw [hn1] at heq
        exact gbb3_ccwLoop_ne θ t₀ (by rw [hτeq]; exact hτ) (by rw [hτeq]; linarith) heq
    have hσsub : σ ⊆ closedBall 0 1 \ ((ball zs r)ᶜ ∪ {zs}) := by
      intro z hz
      obtain ⟨hzX, -, hzne⟩ := hσX z hz
      obtain ⟨⟨h2, h3⟩, h4⟩ := hXr z hzX hzne
      refine ⟨h2, ?_⟩
      rintro (h5 | h5)
      · exact h5 h3
      · exact h4 h5
    -- the open sector
    set A := (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo (1 - h) 1 ×ˢ Ioo a b) with hAdef
    have hAball : A ⊆ ball (0 : ℂ) 1 := by
      rintro z ⟨p, ⟨hp1, -⟩, rfl⟩
      rw [mem_ball_zero_iff, gbb3_norm_ccwLoop, abs_of_pos (by linarith [hp1.1])]
      exact hp1.2
    have hAsub : ball (0 : ℂ) 1 ∩ ball zs δ' ⊆ A := by
      rintro z ⟨hz1, hz2⟩
      rw [mem_ball_zero_iff] at hz1
      rw [mem_ball, dist_eq_norm] at hz2
      have hzs1 : ‖zs‖ = 1 := hpn t₀
      have hδ'h : δ' ≤ h := min_le_left _ _
      have hδ'τ : δ' ≤ τ := min_le_right _ _
      have hzn : 1 - δ' < ‖z‖ := by
        have := norm_sub_norm_le zs z
        rw [hzs1, norm_sub_rev] at this; linarith
      have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hzn; linarith
      set wq := z / zs with hwq
      have hzs0 : zs ≠ 0 := fun h0 => by rw [h0, norm_zero] at hzs1; exact zero_ne_one hzs1
      set θ := t₀ + Complex.arg wq / (2 * π) with hθdef
      have hwqn : ‖wq‖ = ‖z‖ := by rw [hwq, norm_div, hzs1, div_one]
      have hzθ : ccwLoop ‖z‖ θ = z := by
        have h1 := Complex.norm_mul_exp_arg_mul_I wq
        rw [hwqn] at h1
        have h2 : ccwLoop ‖z‖ θ = (‖z‖ : ℂ) * Complex.exp (Complex.arg wq * Complex.I) * zs := by
          rw [gbb3_ccwLoop_eq_mul, hzs, mul_assoc]
          congr 1
          simp only [ccwLoop, Complex.ofReal_one, one_mul, ← Complex.exp_add]
          congr 1
          simp only [hθdef]
          push_cast; field_simp; ring
        rw [h2, h1, hwq, div_mul_cancel₀ _ hzs0]
      have hunit : ‖ccwLoop 1 θ - ccwLoop 1 t₀‖ < 4 * (δ' / 2) := by
        have h1 : ccwLoop 1 θ = z / (‖z‖ : ℂ) := by
          have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hz0).ne'
          rw [eq_div_iff hz', mul_comm, ← gbb3_ccwLoop_eq_mul]
          exact hzθ
        rw [h1, ← hzs]
        have h2 : z / (‖z‖ : ℂ) - zs = (z - zs) + z * ((1 - ‖z‖) / ‖z‖ : ℝ) := by
          have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hz0).ne'
          push_cast; field_simp; ring
        rw [h2]
        calc ‖(z - zs) + z * (((1 - ‖z‖) / ‖z‖ : ℝ) : ℂ)‖
            ≤ ‖z - zs‖ + ‖z‖ * |(1 - ‖z‖) / ‖z‖| := by
              refine (norm_add_le _ _).trans (le_of_eq ?_)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ = ‖z - zs‖ + (1 - ‖z‖) := by
              rw [abs_div, abs_of_nonneg (by linarith), abs_of_pos (norm_pos_iff.2 hz0)]
              field_simp
          _ < 4 * (δ' / 2) := by linarith
      obtain ⟨nθ, hnθ⟩ := gbb3_chord θ t₀ (δ' / 2) (by positivity) hunit
      have hθt : |θ - t₀| ≤ 1 / 2 := by
        rw [hθdef, show t₀ + Complex.arg wq / (2 * π) - t₀ = Complex.arg wq / (2 * π) by ring,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
        have := Complex.abs_arg_le_pi wq
        linarith
      have hn0 : nθ = 0 := by
        have h1 : |(nθ : ℝ)| < 1 := by
          have : |(nθ : ℝ)| ≤ |θ - t₀| + |θ - t₀ - nθ| := by
            calc |(nθ : ℝ)| = |(θ - t₀) - (θ - t₀ - nθ)| := by ring_nf
              _ ≤ |θ - t₀| + |θ - t₀ - nθ| := abs_sub _ _
          linarith
        have : |nθ| < 1 := by exact_mod_cast h1
        exact Int.abs_lt_one_iff.1 this
      rw [hn0, Int.cast_zero, sub_zero] at hnθ
      refine ⟨(‖z‖, θ), ⟨⟨by linarith, hz1⟩, ?_, ?_⟩, hzθ⟩
      · rw [abs_lt] at hnθ; linarith [hnθ.1]
      · rw [abs_lt] at hnθ; linarith [hnθ.2]
    -- the eventual statements
    have hb0 : 0 < |b - t₀| := by rw [hbdef, show t₀ + τ - t₀ = τ by ring, abs_of_pos hτ]; exact hτ
    have hbτ : |b - t₀| < τ₀ := by
      rw [hbdef, show t₀ + τ - t₀ = τ by ring, abs_of_pos hτ]; linarith
    have ha0 : 0 < |a - t₀| := by
      rw [hadef, show t₀ - τ - t₀ = -τ by ring, abs_neg, abs_of_pos hτ]; exact hτ
    have haτ : |a - t₀| < τ₀ := by
      rw [hadef, show t₀ - τ - t₀ = -τ by ring, abs_neg, abs_of_pos hτ]; linarith
    filter_upwards [hconc δ' hδ', (hpt b hb0 hbτ).eventually (Metric.ball_mem_nhds _ hη),
      (hpt a ha0 haτ).eventually (Metric.ball_mem_nhds _ hη),
      gbb3_unif0 hlim σ hσsub hσc (m₀ / 2) (by positivity),
      gbb3_unif1 hlim hDU σ hσsub hσc 1 one_pos] with k hk1 hk2 hk3 hk4 hk5
    intro Lk hLc hLE
    -- the endpoints are close
    have hEb : ‖E (Q b) - E qs‖ < η := by
      have := hτ₁E (x := b) (by simp [hbdef, hτ.ne']) (by
        rw [Real.dist_eq, hbdef, show t₀ + τ - t₀ = τ by ring, abs_of_pos hτ]; linarith)
      rwa [dist_eq_norm] at this
    have hEa : ‖E (Q a) - E qs‖ < η := by
      have := hτ₁E (x := a) (by simp [hadef, hτ.ne']) (by
        rw [Real.dist_eq, hadef, show t₀ - τ - t₀ = -τ by ring, abs_neg, abs_of_pos hτ]; linarith)
      rwa [dist_eq_norm] at this
    simp only [Set.mem_preimage, mem_ball, dist_eq_norm] at hk2 hk3
    have hclose : ‖ccwLoop 1 (Lk b) - ccwLoop 1 (Lk a)‖ < 4 * η := by
      rw [← hLE, ← hLE]
      calc ‖E (c k b) - E (c k a)‖
          = ‖(E (c k b) - E (Q b)) + (E (Q b) - E qs) - (E (Q a) - E qs) - (E (c k a) - E (Q a))‖ := by
            congr 1; ring
        _ ≤ ‖E (c k b) - E (Q b)‖ + ‖E (Q b) - E qs‖ + ‖E (Q a) - E qs‖ + ‖E (c k a) - E (Q a)‖ := by
            refine (norm_sub_le _ _).trans ?_
            gcongr
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact norm_add_le _ _
        _ < 4 * η := by linarith
    obtain ⟨n, hn⟩ := gbb3_chord _ _ η hη hclose
    by_contra hsmall
    push_neg at hsmall
    have hηδ : η ≤ δ := min_le_left _ _
    have hn0 : n = 0 := by
      have h1 : |(n : ℝ)| < 1 := by
        have : |(n : ℝ)| ≤ |Lk b - Lk a| + |Lk b - Lk a - n| := by
          calc |(n : ℝ)| = |(Lk b - Lk a) - (Lk b - Lk a - n)| := by ring_nf
            _ ≤ |Lk b - Lk a| + |Lk b - Lk a - n| := abs_sub _ _
        linarith
      have : |n| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 this
    rw [hn0, Int.cast_zero, sub_zero] at hn
    -- the action of the arc is small
    have hact : |∫ t in a..b, liouville (e (c k t)) (fderiv ℝ e (c k t) (deriv (c k) t))| ≤ γ / 4 := by
      have h1 := hCK (c k) Lk a b hab.le (hcB k).1 (fun t _ => hcK k t) (fun t _ => (hcB k).2 t)
        hLc.continuousOn (fun t _ => hLE t)
      have h2 : CK * |Lk b - Lk a| ≤ C' * η := by
        calc CK * |Lk b - Lk a| ≤ C' * |Lk b - Lk a| :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
          _ ≤ C' * η := mul_le_mul_of_nonneg_left hn.le hC'pos.le
      have h3 : C' * η ≤ γ / 4 := by
        have : η ≤ γ / (4 * C') := min_le_right _ _
        calc C' * η ≤ C' * (γ / (4 * C')) := mul_le_mul_of_nonneg_left this hC'pos.le
          _ = γ / 4 := by field_simp
      linarith
    -- the energy of the sector
    obtain ⟨⟨-, hsm, hne', hhol', -, -⟩, -⟩ := hu k
    simp only [Finset.coe_empty, diff_empty] at hsm hne' hhol'
    set W : ℂ → V 1 := fun z => proj H (u k z) with hWdef
    have hWsm : ContDiffOn ℝ 2 W (closedBall 0 1) := by
      intro z hz
      exact ((contDiffAt_aCoord_proj H hH _ (hne' z hz)).2.of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp_contDiffWithinAt z
        ((hsm z hz).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    have hσB : ∀ z ∈ σ, ‖W z‖ ≤ B ∧ ‖fderivWithin ℝ W (closedBall 0 1) z‖ ≤ Mt := by
      intro z hz
      obtain ⟨hzX, hzb, hzne⟩ := hσX z hz
      have hvw : v z = w z := (hwv z hzX hzne).symm
      have hY' : u k z ∈ Y' := by
        rw [hY'eq]
        refine mem_iUnion₂.2 ⟨w z, mem_image_of_mem _ hzX, mem_closedBall.2 ?_⟩
        rw [dist_eq_norm, ← hvw]; exact (hk4 z hz).le
      refine ⟨(hBp _ hY').trans (le_max_left _ _), ?_⟩
      have hzD : z ∈ closedBall (0 : ℂ) 1 := hzX.1
      have hdu : DifferentiableWithinAt ℝ (u k) (closedBall 0 1) z :=
        ((hsm z hzD).differentiableWithinAt (by simp))
      have hdp : DifferentiableAt ℝ (proj H) (u k z) :=
        (hpd _ hY').differentiableAt (by simp)
      have hcomp : fderivWithin ℝ W (closedBall 0 1) z =
          (fderiv ℝ (proj H) (u k z)).comp (fderivWithin ℝ (u k) (closedBall 0 1) z) :=
        fderiv_comp_fderivWithin z hdp hdu (hDU z hzD)
      have hUz : ball zs s ∩ {zs}ᶜ ∈ 𝓝 z :=
        inter_mem (isOpen_ball.mem_nhds hzb) (isOpen_compl_singleton.mem_nhds hzne)
      have hset : X ∩ (ball zs s ∩ {zs}ᶜ) = closedBall 0 1 ∩ (ball zs s ∩ {zs}ᶜ) := by
        ext y; constructor
        · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, ball_subset_closedBall h3.1⟩, h3⟩
      have hfv : fderivWithin ℝ v (closedBall 0 1) z = fderivWithin ℝ w X z := by
        calc fderivWithin ℝ v (closedBall 0 1) z
            = fderivWithin ℝ v (closedBall 0 1 ∩ (ball zs s ∩ {zs}ᶜ)) z :=
              (fderivWithin_inter hUz).symm
          _ = fderivWithin ℝ w (closedBall 0 1 ∩ (ball zs s ∩ {zs}ᶜ)) z :=
              fderivWithin_congr (fun y hy => (hwv y ⟨hy.1, ball_subset_closedBall hy.2.1⟩ hy.2.2).symm)
                hvw
          _ = fderivWithin ℝ w (X ∩ (ball zs s ∩ {zs}ᶜ)) z := by rw [hset]
          _ = fderivWithin ℝ w X z := fderivWithin_inter hUz
      have h1 : ‖fderivWithin ℝ (u k) (closedBall 0 1) z‖ ≤ max Mw 0 + 1 := by
        have := hk5 z hz
        rw [hfv] at this
        linarith [hMw z hzX, le_max_left Mw 0]
      rw [hcomp]
      calc ‖(fderiv ℝ (proj H) (u k z)).comp (fderivWithin ℝ (u k) (closedBall 0 1) z)‖
          ≤ ‖fderiv ℝ (proj H) (u k z)‖ * ‖fderivWithin ℝ (u k) (closedBall 0 1) z‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ max Cp 0 * (max Mw 0 + 1) := by
            gcongr
            · exact le_max_of_le_left (hCp _ hY')
        _ = Mt := rfl
    obtain ⟨hint, hflux⟩ := integral_omega0_polarSector_le W hWsm (1 - h) a b B Mt
      (by linarith) (by linarith) hab (by linarith) (fun z hz => (hσB z hz).1)
      (fun z hz => (hσB z hz).2)
    -- the outer arc is the boundary curve
    have hout : (∫ θ in a..b, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) =
        ∫ t in a..b, liouville (e (c k t)) (fderiv ℝ e (c k t) (deriv (c k) t)) := by
      have hfun : (fun t => W (ccwLoop 1 t)) = fun t => e (c k t) := by
        funext t
        simp only [hWdef, huc]
        exact gbb3_proj_of_mem H hH _ (hemb.2.2.1 (hKρ (hcK k t)))
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hfun]
      rw [show W (ccwLoop 1 θ) = e (c k θ) from congrFun hfun θ]
      have := fderiv_comp_deriv (l := e) (f := c k) θ
        (hemb.1.differentiable (by simp) _) ((hcB k).1.differentiable one_ne_zero θ)
      simp only [Function.comp_def] at this
      rw [this]
    -- the energy bound
    have hnn : 0 ≤ᵐ[volume.restrict A] fun z => omega0 (ds W z) (dt W z) := by
      refine ae_restrict_of_ae_restrict_of_subset hAball
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
      have := (energyDensity_nonneg_of_isJHolomorphicOn H hH J hJ (ball 0 1) (u k)
        (fun y hy => hne' y (ball_subset_closedBall hy)) hhol' (fun _ => 0)
        ⟨contDiff_const, monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩ hz).2
      exact this
    have hEA : dlambdaEnergy H A (u k) = ENNReal.ofReal (∫ z in A, omega0 (ds W z) (dt W z)) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    have hγA : γ < ∫ z in A, omega0 (ds W z) (dt W z) := by
      have h1 : ENNReal.ofReal γ < dlambdaEnergy H A (u k) :=
        lt_of_lt_of_le hk1 (lintegral_mono_set hAsub)
      rw [hEA] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hγ.le).1 h1
    have hbound : (2 * ((1 : ℕ) : ℝ) + 2) * B * Mt * (2 * π * (b - a) + 2 * (1 - (1 - h))) ≤ γ / 4 := by
      have hba : b - a = 2 * τ := by rw [hbdef, hadef]; ring
      rw [hba]
      have h1 : 4 * B * Mt ≤ Λ := by linarith
      have h2 : 0 ≤ 4 * π * τ + 2 * h := by positivity
      calc (2 * ((1 : ℕ) : ℝ) + 2) * B * Mt * (2 * π * (2 * τ) + 2 * (1 - (1 - h)))
          = 4 * B * Mt * (4 * π * τ + 2 * h) := by push_cast; ring
        _ ≤ Λ * (4 * π * τ + 2 * h) := mul_le_mul_of_nonneg_right h1 h2
        _ = Λ * (4 * π) * τ + Λ * 2 * h := by ring
        _ ≤ Λ * (4 * π) * (γ / (32 * π * Λ)) + Λ * 2 * (γ / (16 * Λ)) := by gcongr
        _ = γ / 4 := by field_simp; ring
    rw [hout] at hflux
    have := le_abs_self (∫ t in a..b, liouville (e (c k t)) (fderiv ℝ e (c k t) (deriv (c k) t)))
    have hfl := hflux
    have h1 := lt_of_lt_of_le hγA hfl
    have h2 := add_le_add this hbound
    have h3 := lt_of_lt_of_le h1 h2
    linarith [hact]
  obtain ⟨τ, hτ, hτδ, hev⟩ := hbig
  filter_upwards [hev] with k hk
  obtain ⟨Lk, hLc, hLE⟩ := hlift k
  have hm := hk Lk hLc hLE
  refine ⟨min (Lk (t₀ - τ)) (Lk (t₀ + τ)), fun s' hs' => ?_⟩
  obtain ⟨t, ht, hLt⟩ := gbb3_cover Lk (t₀ - τ) (t₀ + τ) δ (by linarith) hLc.continuousOn hm s' hs'
  refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  rw [← hLt, ← hLE t]
  exact hleafE _ (hcK k t)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ γ : ℝ) (hγ : 0 < γ)
    (hconc : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (u k))
    (r : ℝ) (hr : 0 < r) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}))
    (hv₀ : ∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v)
    (hE : energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K)
    (hlim : TendstoCInftyLocWithin u v (closedBall 0 1)
      ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀}))
    (s : ℝ) (hs : 0 < s) (hsr : s < r) (w : ℂ → V 1)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ closedBall (ccwLoop 1 t₀) s))
    (hwv : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall (ccwLoop 1 t₀) s, z ≠ ccwLoop 1 t₀ → w z = v z) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s' ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s')) :=
  eventually_sameLeaf_cover_of_tendsto_smooth_limit_aux H hH J hJ P e z₀ he K hK hK₁ hK₀ u c hu hc t₀ γ hγ hconc r hr v hv hv₀ hhol hE hb hlim s hs hsr w hw hwv
