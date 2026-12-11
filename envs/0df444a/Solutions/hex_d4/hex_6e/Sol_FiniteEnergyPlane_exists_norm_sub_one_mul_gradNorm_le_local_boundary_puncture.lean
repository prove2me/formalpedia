-- Prove2me | solution 1 for FiniteEnergyPlane.exists_norm_sub_one_mul_gradNorm_le_local_boundary_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T15:28:43.406822+00:00
-- url     : https://prove2.me/submissions/424533b9-1662-4727-8a5d-b4cf9c4d7a09

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_36.hex_d5.Thm_FiniteEnergyPlane_exists_blowup_points_within
import Theorems.hex_2d.hex_93.Thm_FiniteEnergyPlane_exists_halfPlane_of_gradNorm_le
import Theorems.hex_22.hex_86.Thm_FiniteEnergyPlane_eq_of_halfPlane_dlambdaEnergy_eq_zero
import Theorems.hex_58.hex_fb.Thm_FiniteEnergyPlane_tendsto_dlambdaEnergy_inter_ball
import Theorems.hex_1c.hex_58.Thm_FiniteEnergyPlane_rescale_isFiniteEnergyCurve
import Theorems.hex_62.hex_f5.Thm_FiniteEnergyPlane_exists_plane_of_gradNorm_le
import Theorems.hex_3d.hex_ee.Thm_FiniteEnergyPlane_dlambdaEnergy_pos_of_plane
import Theorems.hex_f1.hex_b9.Thm_FiniteEnergyPlane_dlambdaEnergy_univ_eq_zero_of_ball
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_19.hex_a4.Thm_FiniteEnergyPlane_gradNorm_comp_of_differentiableAt
import Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Energy is monotone in the domain. -/
theorem gbb2_energy_mono {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) {A B : Set ℂ} (h : A ⊆ B) :
    energy H A u ≤ energy H B u :=
  iSup₂_mono fun _ _ => lintegral_mono_set h

/-- `dλ`-energy is monotone in the domain. -/
theorem gbb2_dlambda_mono {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) {A B : Set ℂ} (h : A ⊆ B) :
    dlambdaEnergy H A u ≤ dlambdaEnergy H B u :=
  lintegral_mono_set h

/-- `dλ`-energy is bounded by Hofer's energy. -/
theorem gbb2_dlambda_le_energy {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (A : Set ℂ) :
    dlambdaEnergy H A u ≤ energy H A u := by
  have hadm : Admissible (fun _ : ℝ => (1 : ℝ)) :=
    ⟨contDiff_const, monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  refine le_trans (le_of_eq ?_)
    (le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : Admissible φ) =>
      ∫⁻ z in A, ENNReal.ofReal (energyDensity H φ u z)) _ hadm)
  simp [dlambdaEnergy, energyDensity, dlambdaDensity]

/-- Half-disk core of the boundary gradient bound, with the puncture at `0`. -/
theorem gbb2_gcore (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρe : ℝ) (he : IsEmbeddedDisk H e ρe)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρe) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (v : ℂ → V 1) (hv : ContDiffOn ℝ ∞ v (({z : ℂ | 0 ≤ z.im} ∩ ball 0 r₀) \ {0}))
    (hv0 : ∀ z ∈ (({z : ℂ | 0 ≤ z.im} ∩ ball 0 r₀) \ {0}), v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) ({z : ℂ | 0 < z.im} ∩ ball 0 r₀) v)
    (hE : energy H ({z : ℂ | 0 < z.im} ∩ ball 0 r₀) v < ⊤)
    (hb : ∀ x : ℝ, x ≠ 0 → |x| < r₀ → v x ∈ e '' K) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ w : ℂ, 0 < w.im → ‖w‖ < r → ‖w‖ * gradNorm H v w ≤ C := by
  classical
  set Hc : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ ball 0 r₀ with hHc
  set Hp : Set ℂ := {z : ℂ | 0 < z.im} ∩ ball 0 r₀ with hHp
  set Ω : Set ℂ := Hc \ {0} with hΩ
  have hHpo : IsOpen Hp := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hHpHc : Hp ⊆ Hc := fun z hz =>
    ⟨show (0 : ℝ) ≤ z.im from le_of_lt (show (0 : ℝ) < z.im from hz.1), hz.2⟩
  have hHpΩ : Hp ⊆ Ω := fun z hz => ⟨hHpHc hz, fun h => by
    rw [Set.mem_singleton_iff] at h; have := hz.1; rw [h] at this; simp at this⟩
  have hHpΩ' : ∀ {z : ℂ}, 0 < z.im → z ∈ Ω → z ∈ Hp := fun h1 h2 => ⟨h1, h2.1.2⟩
  -- membership from the half-plane and the radius
  have hmemHp : ∀ z : ℂ, 0 < z.im → ‖z‖ < r₀ → z ∈ Hp := fun z h1 h2 =>
    ⟨h1, mem_ball_zero_iff.2 h2⟩
  have hmemΩ : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r₀ → z ≠ 0 → z ∈ Ω := fun z h1 h2 h3 =>
    ⟨⟨h1, mem_ball_zero_iff.2 h2⟩, h3⟩
  obtain ⟨hAC, hprojs, haCs, hsurf, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hud : UniqueDiffOn ℝ Ω := by
    have hconv : Convex ℝ Hc :=
      (convex_halfSpace_ge Complex.imLm.isLinear 0).inter (convex_ball 0 r₀)
    have hint : (interior Hc).Nonempty :=
      ⟨((r₀ / 2 : ℝ) : ℂ) * Complex.I, hHpo.subset_interior_iff.2 hHpHc
        ⟨by simp [hr₀], mem_ball_zero_iff.2 (by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity)]; linarith)⟩⟩
    have := (uniqueDiffOn_convex hconv hint).inter (isOpen_compl_singleton (x := (0 : ℂ)))
    simpa [hΩ, Set.diff_eq] using this
  have hA : ContDiffOn ℝ ∞ (fun z => aCoord H (v z)) Ω :=
    haCs.comp hv (fun z hz => hv0 z hz)
  have hP : ContDiffOn ℝ ∞ (fun z => proj H (v z)) Ω :=
    hprojs.comp hv (fun z hz => hv0 z hz)
  set G : ℂ → ℝ := fun x => ‖fderivWithin ℝ (fun z => aCoord H (v z)) Ω x‖ +
    ‖fderivWithin ℝ (fun z => proj H (v z)) Ω x‖ with hGdef
  have hGc : ContinuousOn G Ω :=
    (hA.continuousOn_fderivWithin hud (by simp)).norm.add
      (hP.continuousOn_fderivWithin hud (by simp)).norm
  have hG0 : ∀ x, 0 ≤ G x := fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hGeq : ∀ x ∈ Hp, G x = gradNorm H v x := by
    intro x hx
    have hn : Ω ∈ 𝓝 x := Filter.mem_of_superset (hHpo.mem_nhds hx) hHpΩ
    simp only [hGdef, gradNorm, fderivWithin_of_mem_nhds hn]
  by_contra hcon
  push_neg at hcon
  choose w hwim hwr hw using fun k : ℕ => hcon (min r₀ 1 / ((k : ℝ) + 1) / 4) (by positivity) k
  set s : ℕ → ℝ := fun k => ‖w k‖ with hsdef
  have hwne : ∀ k, w k ≠ 0 := fun k h => by have := hwim k; rw [h] at this; simp at this
  have hspos : ∀ k, 0 < s k := fun k => norm_pos_iff.2 (hwne k)
  have hsq : ∀ k, s k < min r₀ 1 / 4 := fun k => by
    have hm0 : 0 < min r₀ 1 := lt_min hr₀ one_pos
    have h1 : min r₀ 1 / ((k : ℝ) + 1) ≤ min r₀ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have := hwr k
    show ‖w k‖ < min r₀ 1 / 4
    linarith
  have hsr : ∀ k, 5 * s k / 4 < r₀ := fun k => by
    have := hsq k; have := min_le_left r₀ 1; linarith [hspos k]
  have hs0 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => hspos k⟩
    have hb' : Tendsto (fun k : ℕ => min r₀ 1 / ((k : ℝ) + 1) / 4) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (min r₀ 1)).div_const (4 : ℝ)
      simpa [div_eq_mul_inv] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb'
      (fun k => (hspos k).le) (fun k => (hwr k).le)
  have hann : ∀ k (ξ : ℂ), ‖ξ‖ ≤ 1 / 4 →
      3 * s k / 4 ≤ ‖w k + s k • ξ‖ ∧ ‖w k + s k • ξ‖ ≤ 5 * s k / 4 := by
    intro k ξ hξ
    have hsk := hspos k
    have h2 : ‖s k • ξ‖ ≤ s k / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsk]; nlinarith
    have h3 := norm_sub_norm_le (w k) (-(s k • ξ))
    rw [sub_neg_eq_add, norm_neg] at h3
    have h4 := norm_add_le (w k) (s k • ξ)
    have : ‖w k‖ = s k := rfl
    constructor <;> linarith
  set g : ℕ → ℂ → ℝ := fun k ξ => s k * G (w k + s k • ξ) with hgdef
  set F : ℕ → Set ℂ := fun k => {ξ : ℂ | 0 ≤ (w k + s k • ξ).im} with hFdef
  have hFc : ∀ k, IsClosed (F k) := fun k =>
    isClosed_le continuous_const (Complex.continuous_im.comp (by fun_prop))
  have hF0 : ∀ k, (0 : ℂ) ∈ F k := fun k => by simp [hFdef, (hwim k).le]
  have hmapΩ : ∀ k (ξ : ℂ), ‖ξ‖ ≤ 1 / 4 → ξ ∈ F k → w k + s k • ξ ∈ Ω := by
    intro k ξ hξ hF
    refine ⟨⟨hF, mem_ball_zero_iff.2 (lt_of_le_of_lt (hann k ξ hξ).2 (hsr k))⟩, fun h => ?_⟩
    rw [Set.mem_singleton_iff] at h
    have := (hann k ξ hξ).1
    rw [h, norm_zero] at this
    linarith [hspos k]
  have hgc : ∀ k, ContinuousOn (g k) (closedBall 0 (1 / 4) ∩ F k) := fun k => by
    have hlin : Continuous (fun ξ : ℂ => w k + s k • ξ) := by fun_prop
    exact continuous_const.continuousOn.mul (hGc.comp hlin.continuousOn
      (fun ξ hξ => hmapΩ k ξ (mem_closedBall_zero_iff.1 hξ.1) hξ.2))
  have hg0 : ∀ k ξ, 0 ≤ g k ξ := fun k ξ => mul_nonneg (hspos k).le (hG0 _)
  have hg00 : ∀ k, g k 0 = ‖w k‖ * gradNorm H v (w k) := fun k => by
    simp only [hgdef, smul_zero, add_zero]
    rw [hGeq _ (hmemHp _ (hwim k) (by
      have := hsq k; have := min_le_left r₀ 1; show s k < r₀; linarith [hspos k]))]
  have hpos : ∀ k, 0 < g k ((fun _ => (0 : ℂ)) k) := fun k => by
    simp only [hg00]; exact lt_of_le_of_lt (Nat.cast_nonneg k) (hw k)
  have hblow : Tendsto (fun k => g k ((fun _ => (0 : ℂ)) k)) atTop atTop := by
    simp only [hg00]
    exact tendsto_atTop_mono (fun k => (hw k).le) tendsto_natCast_atTop_atTop
  obtain ⟨ζ, ε, hε, hε0, hεR, -, hRpos, hζF, hsub, hdbl⟩ :=
    exists_blowup_points_within g F (fun _ => 0) (1 / 4) (by norm_num) hFc hF0 hgc hg0 hpos hblow
  have hζn : ∀ k, ‖ζ k‖ ≤ 1 / 4 := fun k =>
    mem_closedBall_zero_iff.1 (hsub k (mem_closedBall_self (hε k).le))
  set R : ℕ → ℝ := fun k => g k (ζ k) with hR
  set z₀ : ℕ → ℂ := fun k => w k + s k • ζ k with hz₀
  set t : ℕ → ℝ := fun k => s k / R k with htdef
  set ρ : ℕ → ℝ := fun k => ε k * R k with hρ
  have htpos : ∀ k, 0 < t k := fun k => div_pos (hspos k) (hRpos k)
  have hpt : ∀ k (ξ : ℂ), z₀ k + t k • ξ = w k + s k • (ζ k + (R k)⁻¹ • ξ) := by
    intro k ξ
    simp only [hz₀, htdef, smul_add, smul_smul, div_eq_mul_inv]
    abel
  have htG : ∀ k, t k * G (z₀ k) = 1 := fun k => by
    have hR' : R k = s k * G (z₀ k) := rfl
    have h1 := hRpos k
    have h2 := hspos k
    show s k / R k * G (z₀ k) = 1
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq h1.ne']
  have hB : ∀ k (ξ : ℂ), ‖ξ‖ ≤ ρ k → 0 ≤ (z₀ k + t k • ξ).im →
      z₀ k + t k • ξ ∈ Ω ∧ t k * G (z₀ k + t k • ξ) ≤ 2 ∧
        ‖z₀ k + t k • ξ‖ ≤ 5 * s k / 4 := by
    intro k ξ hξ him
    have hRk := hRpos k
    have hη : ζ k + (R k)⁻¹ • ξ ∈ closedBall (ζ k) (ε k) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hRk), inv_mul_le_iff₀ hRk]
      simpa [hρ, mul_comm] using hξ
    have hηF : ζ k + (R k)⁻¹ • ξ ∈ F k := by
      show 0 ≤ (w k + s k • (ζ k + (R k)⁻¹ • ξ)).im
      rw [← hpt]; exact him
    have hηn : ‖ζ k + (R k)⁻¹ • ξ‖ ≤ 1 / 4 := mem_closedBall_zero_iff.1 (hsub k hη)
    rw [hpt]
    refine ⟨hmapΩ k _ hηn hηF, ?_, (hann k _ hηn).2⟩
    have h := hdbl k _ ⟨hη, hηF⟩
    simp only [hgdef] at h
    have e1 : t k * G (w k + s k • (ζ k + (R k)⁻¹ • ξ)) =
        (s k * G (w k + s k • (ζ k + (R k)⁻¹ • ξ))) / R k := by
      rw [htdef]; ring
    rw [e1, div_le_iff₀ hRk]
    exact h
  -- common facts
  have hvfe : IsFiniteEnergyCurve H J Hp v :=
    ⟨hv.mono hHpΩ, fun z hz => hv0 z (hHpΩ hz), hhol, hE⟩
  have hρpos : ∀ k, 0 < ρ k := fun k => mul_pos (hε k) (hRpos k)
  have hz₀Ω : ∀ k, z₀ k ∈ Ω := fun k => by
    have hF : (0 : ℝ) ≤ (z₀ k + t k • (0 : ℂ)).im := by
      rw [smul_zero, add_zero]; exact hζF k
    have h := (hB k 0 (by simpa using (hρpos k).le) hF).1
    simpa using h
  have hGz₀ : ∀ k, 0 < G (z₀ k) := fun k => by
    have h := htG k
    by_contra hc
    push_neg at hc
    have : t k * G (z₀ k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (htpos k).le hc
    linarith
  set Cn : ℝ := (energy H Hp v).toReal with hCn
  have hEC : energy H Hp v = ENNReal.ofReal Cn := by rw [hCn, ENNReal.ofReal_toReal hE.ne]
  have hD1 : dlambdaEnergy H (Hp ∩ ball 0 1) v ≠ ⊤ :=
    ne_top_of_le_ne_top hE.ne ((gbb2_dlambda_mono H v Set.inter_subset_left).trans
      (gbb2_dlambda_le_energy H v Hp))
  have h3s : Tendsto (fun k => 3 * s k / 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => by
      have := hspos k; show (0 : ℝ) < 3 * s k / 2; positivity⟩
    have h2 := (tendsto_nhdsWithin_iff.1 hs0).1
    simpa using (h2.const_mul 3).div_const 2
  have htail : Tendsto (fun k => dlambdaEnergy H (Hp ∩ ball 0 (3 * s k / 2)) v) atTop (𝓝 0) :=
    (tendsto_dlambdaEnergy_inter_ball H v Hp hHpo.measurableSet 0 hD1).comp h3s
  have hdl : ∀ k (x : ℂ) (c : ℝ), 0 < c → ∀ S : Set ℂ,
      (∀ ξ ∈ S, x + t k • ξ ∈ Hp ∩ ball 0 (3 * s k / 2)) →
      dlambdaEnergy H S (fun ξ => c • v (x + t k • ξ)) ≤
        dlambdaEnergy H (Hp ∩ ball 0 (3 * s k / 2)) v := by
    intro k x c hc S hS
    obtain ⟨-, -, -, hEq⟩ := rescale_isFiniteEnergyCurve H hH J hJ Hp hHpo v hvfe x (t k)
      (htpos k) c hc
    rw [← (hEq _ Set.inter_subset_left (hHpo.measurableSet.inter measurableSet_ball)).2]
    exact gbb2_dlambda_mono H _ hS
  have hen : ∀ k (x : ℂ) (c : ℝ), 0 < c → ∀ S : Set ℂ, (∀ ξ ∈ S, x + t k • ξ ∈ Hp) →
      energy H S (fun ξ => c • v (x + t k • ξ)) ≤ ENNReal.ofReal Cn := by
    intro k x c hc S hS
    obtain ⟨-, -, -, hEq⟩ := rescale_isFiniteEnergyCurve H hH J hJ Hp hHpo v hvfe x (t k)
      (htpos k) c hc
    rw [← hEC, ← (hEq _ subset_rfl hHpo.measurableSet).1]
    exact gbb2_energy_mono H _ hS
  have hgr : ∀ k (x : ℂ) (c : ℝ), 0 < c → ∀ ξ, x + t k • ξ ∈ Hp →
      gradNorm H (fun ξ => c • v (x + t k • ξ)) ξ = t k * G (x + t k • ξ) := by
    intro k x c hc ξ hξ
    obtain ⟨-, -, hG, -⟩ := rescale_isFiniteEnergyCurve H hH J hJ Hp hHpo v hvfe x (t k)
      (htpos k) c hc
    rw [hG ξ hξ, hGeq _ hξ]
  have hin3 : ∀ k, ∀ y : ℂ, ‖y‖ ≤ 5 * s k / 4 → y ∈ ball (0 : ℂ) (3 * s k / 2) := fun k y hy =>
    mem_ball_zero_iff.2 (by linarith [hspos k])
  by_cases hcase : ∃ D : ℝ, ∃ᶠ k in atTop, (z₀ k).im / t k ≤ D
  · -- boundary regime: recentre at the foot point on the real axis
    obtain ⟨D, hD⟩ := hcase
    obtain ⟨ψ, hψ, hψD⟩ := Filter.extraction_of_frequently_atTop hD
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    have hz₀im : ∀ k, 0 ≤ (z₀ k).im := fun k => (hz₀Ω k).1.1
    have hdnn : ∀ k, 0 ≤ (z₀ k).im / t k := fun k => div_nonneg (hz₀im k) (htpos k).le
    set x : ℕ → ℂ := fun j => (((z₀ (ψ j)).re : ℝ) : ℂ) with hx
    set V : ℕ → ℂ → V 1 := fun j ξ => v (x j + t (ψ j) • ξ) with hV
    set R' : ℕ → ℝ := fun j => ρ (ψ j) - D with hR'
    have hR'inf : Tendsto R' atTop atTop := by
      simpa [hR', sub_eq_add_neg] using
        Filter.tendsto_atTop_add_const_right _ (-D) (hεR.comp hψt)
    have hxe : ∀ j (ξ : ℂ), x j + t (ψ j) • ξ =
        z₀ (ψ j) + t (ψ j) • (ξ - Complex.I * (((z₀ (ψ j)).im / t (ψ j) : ℝ) : ℂ)) := by
      intro j ξ
      have htj := (htpos (ψ j)).ne'
      apply Complex.ext <;> simp [hx, Complex.real_smul] <;> field_simp <;> ring
    have him : ∀ j (ξ : ℂ), (x j + t (ψ j) • ξ).im = t (ψ j) * ξ.im := by
      intro j ξ; simp [hx, Complex.real_smul]
    have hBB : ∀ j (ξ : ℂ), 0 ≤ ξ.im → ‖ξ‖ < R' j →
        x j + t (ψ j) • ξ ∈ Ω ∧ t (ψ j) * G (x j + t (ψ j) • ξ) ≤ 2 ∧
          ‖x j + t (ψ j) • ξ‖ ≤ 5 * s (ψ j) / 4 := by
      intro j ξ hξ hξR
      have hn : ‖ξ - Complex.I * (((z₀ (ψ j)).im / t (ψ j) : ℝ) : ℂ)‖ ≤ ρ (ψ j) := by
        have h1 := norm_sub_le ξ (Complex.I * (((z₀ (ψ j)).im / t (ψ j) : ℝ) : ℂ))
        have h2 : ‖Complex.I * (((z₀ (ψ j)).im / t (ψ j) : ℝ) : ℂ)‖ = (z₀ (ψ j)).im / t (ψ j) := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hdnn _)]
        have h3 := hψD j
        simp only [hR'] at hξR
        linarith
      have hi : 0 ≤ (z₀ (ψ j) + t (ψ j) •
          (ξ - Complex.I * (((z₀ (ψ j)).im / t (ψ j) : ℝ) : ℂ))).im := by
        rw [← hxe, him]; exact mul_nonneg (htpos _).le hξ
      rw [hxe]; exact hB _ _ hn hi
    have hHpS0 : ∀ j (ξ : ℂ), 0 < ξ.im → 0 < (x j + t (ψ j) • ξ).im := fun j ξ hξ => by
      rw [him]; exact mul_pos (htpos _) hξ
    have hHpS : ∀ j (ξ : ℂ), 0 < ξ.im → ‖ξ‖ < R' j → x j + t (ψ j) • ξ ∈ Hp := fun j ξ hξ hξR =>
      hHpΩ' (hHpS0 j ξ hξ) (hBB j ξ hξ.le hξR).1
    have haff : ∀ j, ContDiff ℝ ∞ (fun ξ : ℂ => x j + t (ψ j) • ξ) := fun j => by fun_prop
    have hv' : ∀ j, ContDiffOn ℝ ∞ (V j) {z | 0 ≤ z.im ∧ ‖z‖ < R' j} := fun j =>
      hv.comp (haff j).contDiffOn fun ξ hξ => (hBB j ξ hξ.1 hξ.2).1
    have hv₀' : ∀ j, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R' j → V j z ≠ 0 := fun j z h1 h2 =>
      hv0 _ (hBB j z h1 h2).1
    have hhol' : ∀ j, JHolomorphic.IsJHolomorphicOn (Jtilde H J)
        {z | 0 < z.im ∧ ‖z‖ < R' j} (V j) := fun j =>
      isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) Hp _ v hhol
        (fun z hz => hAC.2.2 (v z) (hv0 z (hHpΩ hz))) _
        (fun ξ hξ => ⟨by
          have : (fun ξ : ℂ => x j + t (ψ j) • ξ) = fun ξ => x j + (t (ψ j) : ℂ) * ξ := by
            funext ξ; rw [Complex.real_smul]
          rw [this]; fun_prop, hHpS j ξ hξ.1 hξ.2⟩)
    have hb' : ∀ j, ∀ x' : ℝ, |x'| < R' j → V j x' ∈ e '' K := by
      intro j x' hx'
      have hnx : ‖(x' : ℂ)‖ < R' j := by rwa [Complex.norm_real, Real.norm_eq_abs]
      have hΩx := (hBB j x' (by simp) hnx).1
      have heq : x j + t (ψ j) • (x' : ℂ) = (((z₀ (ψ j)).re + t (ψ j) * x' : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hx, Complex.real_smul]
      show v (x j + t (ψ j) • (x' : ℂ)) ∈ e '' K
      rw [heq] at hΩx ⊢
      refine hb _ (fun h0 => hΩx.2 ?_) ?_
      · rw [h0]; simp
      · have := mem_ball_zero_iff.1 hΩx.1.2
        rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have hC' : ∀ j, energy H {z | 0 < z.im ∧ ‖z‖ < R' j} (V j) ≤ ENNReal.ofReal Cn := by
      intro j
      have h := hen (ψ j) (x j) 1 one_pos {z | 0 < z.im ∧ ‖z‖ < R' j}
        fun ξ hξ => hHpS j ξ hξ.1 hξ.2
      simpa only [one_smul] using h
    have hgrad' : ∀ j, ∀ z : ℂ, 0 < z.im → ‖z‖ < R' j → gradNorm H (V j) z ≤ 2 := by
      intro j z hz hzR
      have h := hgr (ψ j) (x j) 1 one_pos z (hHpS j z hz hzR)
      simp only [one_smul] at h
      rw [show V j = fun ξ => v (x j + t (ψ j) • ξ) from rfl, h]
      exact (hBB j z hz.le hzR).2.1
    -- an interior point of definite gradient near the blow-up point
    have hcont : ∀ k, ∃ δ > 0, ∀ y ∈ Ω, dist y (z₀ k) < δ → G (z₀ k) / 2 < G y := by
      intro k
      obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hGc _ (hz₀Ω k)) (G (z₀ k) / 2)
        (by linarith [hGz₀ k])
      refine ⟨δ, hδ, fun y hy hyd => ?_⟩
      have := h hy hyd
      rw [Real.dist_eq, abs_lt] at this
      linarith [this.1]
    choose δ hδ hδG using hcont
    set η : ℕ → ℝ := fun k => min (min (δ k / 2) (r₀ / 8)) (t k) with hη
    have hηpos : ∀ k, 0 < η k := fun k =>
      lt_min (lt_min (by linarith [hδ k]) (by linarith)) (htpos k)
    set p : ℕ → ℂ := fun j =>
      Complex.I * ((((z₀ (ψ j)).im + η (ψ j)) / t (ψ j) : ℝ) : ℂ) with hp
    have hpe : ∀ j, x j + t (ψ j) • p j = z₀ (ψ j) + Complex.I * ((η (ψ j) : ℝ) : ℂ) := by
      intro j
      have htj := (htpos (ψ j)).ne'
      apply Complex.ext <;> simp [hx, hp, Complex.real_smul] <;> field_simp
    have hpim : ∀ j, 0 < (p j).im := fun j => by
      simp only [hp, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add]
      exact div_pos (by linarith [hz₀im (ψ j), hηpos (ψ j)]) (htpos _)
    have hpn : ∀ j, ‖p j‖ ≤ D + 1 := fun j => by
      have htj := htpos (ψ j)
      have hnn : 0 ≤ ((z₀ (ψ j)).im + η (ψ j)) / t (ψ j) :=
        div_nonneg (by linarith [hz₀im (ψ j), hηpos (ψ j)]) htj.le
      rw [hp, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hnn, add_div]
      have h1 : η (ψ j) / t (ψ j) ≤ 1 := (div_le_one htj).2 (min_le_right _ _)
      linarith [hψD j]
    have hp1 : ∀ j, 1 ≤ 2 * gradNorm H (V j) (p j) := by
      intro j
      have hy : x j + t (ψ j) • p j ∈ Hp := by
        refine hHpΩ' (hHpS0 j _ (hpim j)) ?_
        refine ⟨⟨?_, mem_ball_zero_iff.2 ?_⟩, ?_⟩
        · exact (hHpS0 j _ (hpim j)).le
        · rw [hpe]
          have h1 := norm_add_le (z₀ (ψ j)) (Complex.I * ((η (ψ j) : ℝ) : ℂ))
          have h2 : ‖Complex.I * ((η (ψ j) : ℝ) : ℂ)‖ = η (ψ j) := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hηpos _)]
          have h3 : η (ψ j) ≤ r₀ / 8 := (min_le_left _ _).trans (min_le_right _ _)
          have h4 := (hB (ψ j) 0 (by simpa using (hρpos _).le) (by rw [smul_zero, add_zero]; exact hζF (ψ j))).2.2
          simp only [smul_zero, add_zero] at h4
          have h5 := hsq (ψ j)
          have h6 := min_le_left r₀ 1
          linarith
        · intro h0
          have := hHpS0 j _ (hpim j)
          rw [Set.mem_singleton_iff] at h0; rw [h0] at this; simp at this
      have h := hgr (ψ j) (x j) 1 one_pos (p j) hy
      simp only [one_smul] at h
      rw [show V j = fun ξ => v (x j + t (ψ j) • ξ) from rfl, h]
      have hyΩ : x j + t (ψ j) • p j ∈ Ω := hHpΩ hy
      have hyd : dist (x j + t (ψ j) • p j) (z₀ (ψ j)) < δ (ψ j) := by
        rw [hpe, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hηpos _)]
        have := (min_le_left (min (δ (ψ j) / 2) (r₀ / 8)) (t (ψ j))).trans
          (min_le_left (δ (ψ j) / 2) (r₀ / 8))
        linarith [hδ (ψ j)]
      have hG2 := hδG (ψ j) _ hyΩ hyd
      have := htG (ψ j)
      have htj := htpos (ψ j)
      nlinarith
    obtain ⟨φ, hφ, W, hWs, hW0, hWhol, hWE, hWb, hWg, hWnc, hWlim⟩ :=
      exists_halfPlane_of_gradNorm_le H hH J hJ e ρe he K hK hKρ hK₀ V R' hR'inf hv' hv₀' hhol'
        hb' Cn hC' hgrad' (D + 1) p (fun j => ⟨hpim j, hpn j⟩) hp1
    have hzero : ∀ r : ℝ, dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} W = 0 := by
      intro r
      refine le_antisymm ((hWlim r).trans ?_) bot_le
      have hev : ∀ᶠ j in atTop, dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} (V (φ j)) ≤
          dlambdaEnergy H (Hp ∩ ball 0 (3 * s (ψ (φ j)) / 2)) v := by
        filter_upwards [(hR'inf.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop r)]
          with j hj
        have h := hdl (ψ (φ j)) (x (φ j)) 1 one_pos {z | 0 < z.im ∧ ‖z‖ < r} fun ξ hξ => by
          have hξ' : ‖ξ‖ < R' (φ j) := lt_of_lt_of_le hξ.2 hj
          exact ⟨hHpS _ ξ hξ.1 hξ', hin3 _ _ (hBB _ ξ hξ.1.le hξ').2.2⟩
        simpa only [one_smul] using h
      have ht' := htail.comp (hψt.comp hφ.tendsto_atTop)
      calc liminf (fun j => dlambdaEnergy H {z | 0 < z.im ∧ ‖z‖ < r} (V (φ j))) atTop
          ≤ liminf (fun j => dlambdaEnergy H (Hp ∩ ball 0 (3 * s (ψ (φ j)) / 2)) v) atTop :=
            liminf_le_liminf hev
        _ = 0 := ht'.liminf_eq
    have hzeroHp : dlambdaEnergy H {z : ℂ | 0 < z.im} W = 0 := by
      set μ := volume.withDensity (fun z => ENNReal.ofReal (dlambdaDensity H W z)) with hμ
      have hmeas : ∀ r : ℝ, MeasurableSet {z : ℂ | 0 < z.im ∧ ‖z‖ < r} := fun r =>
        (measurableSet_lt measurable_const Complex.measurable_im).inter
          (measurableSet_lt measurable_norm measurable_const)
      have hU : {z : ℂ | 0 < z.im} ⊆ ⋃ N : ℕ, {z : ℂ | 0 < z.im ∧ ‖z‖ < N} := fun z hz => by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
        exact Set.mem_iUnion.2 ⟨N, hz, hN⟩
      have h0 : μ {z : ℂ | 0 < z.im} = 0 := measure_mono_null hU (measure_iUnion_null fun N => by
        rw [hμ, withDensity_apply _ (hmeas N)]; exact hzero N)
      rw [hμ, withDensity_apply _
        (isOpen_lt continuous_const Complex.continuous_im).measurableSet] at h0
      exact h0
    have hS : ∀ x' : ℝ, W x' ∈ energySurface H := fun x' => by
      obtain ⟨y, hy, hyW⟩ := hWb x'
      rw [← hyW]; exact he.2.2.1 (hKρ hy)
    have hconst := eq_of_halfPlane_dlambdaEnergy_eq_zero H hH J hJ W hWs hW0 hWhol
      (lt_of_le_of_lt hWE ENNReal.ofReal_lt_top) hS 2 hWg hzeroHp
    obtain ⟨z₁, z₂, h₁, h₂, hne⟩ := hWnc
    exact hne (hconst z₁ z₂ h₁.le h₂.le)
  · -- interior regime: the rescaled discs stay inside the open half-plane
    push_neg at hcase
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hcase 0)
    set ψ : ℕ → ℕ := fun j => j + N with hψdef
    have hψ : StrictMono ψ := fun a b h => by simp [hψdef]; omega
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    set d : ℕ → ℝ := fun k => (z₀ k).im / t k with hd
    have hdpos : ∀ j, 0 < d (ψ j) := fun j => hN _ (by simp [hψdef])
    have hdinf : Tendsto (fun j => d (ψ j)) atTop atTop :=
      tendsto_atTop.2 fun D => (hψt.eventually (hcase D)).mono fun j hj => hj.le
    set ρ' : ℕ → ℝ := fun j => min (ρ (ψ j)) (d (ψ j)) with hρ'
    have hρ'inf : Tendsto ρ' atTop atTop := tendsto_atTop.2 fun b =>
      (((hεR.comp hψt).eventually_ge_atTop b).and (hdinf.eventually_ge_atTop b)).mono
        fun j hj => le_min hj.1 hj.2
    have hinHp0 : ∀ j ξ, ‖ξ‖ < ρ' j → 0 < (z₀ (ψ j) + t (ψ j) • ξ).im := by
      intro j ξ hξ
      have htj := htpos (ψ j)
      have h1 : ‖ξ‖ < d (ψ j) := lt_of_lt_of_le hξ (min_le_right _ _)
      have h2 : -‖ξ‖ ≤ ξ.im := by
        have := Complex.abs_im_le_norm ξ; rw [abs_le] at this; linarith [this.1]
      have h3 : t (ψ j) * d (ψ j) = (z₀ (ψ j)).im := by
        simp only [hd]; field_simp
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      nlinarith
    have hinHp : ∀ j ξ, ‖ξ‖ < ρ' j → z₀ (ψ j) + t (ψ j) • ξ ∈ Hp := fun j ξ hξ =>
      hHpΩ' (hinHp0 j ξ hξ)
        (hB (ψ j) ξ (le_trans hξ.le (min_le_left _ _)) (le_of_lt (hinHp0 j ξ hξ))).1
    have hinB : ∀ j ξ, ‖ξ‖ < ρ' j →
        z₀ (ψ j) + t (ψ j) • ξ ∈ Ω ∧ t (ψ j) * G (z₀ (ψ j) + t (ψ j) • ξ) ≤ 2 ∧
          ‖z₀ (ψ j) + t (ψ j) • ξ‖ ≤ 5 * s (ψ j) / 4 := fun j ξ hξ =>
      hB (ψ j) ξ (le_trans hξ.le (min_le_left _ _)) (le_of_lt (hinHp0 j ξ hξ))
    set c : ℕ → ℝ := fun j => Real.exp (-2 * aCoord H (v (z₀ (ψ j)))) with hc
    have hcpos : ∀ j, 0 < c j := fun j => Real.exp_pos _
    set v' : ℕ → ℂ → V 1 := fun j ξ => c j • v (z₀ (ψ j) + t (ψ j) • ξ) with hv'
    have hvfe' : ∀ j, IsFiniteEnergyCurve H J (ball 0 (ρ' j)) (v' j) := by
      intro j
      obtain ⟨h0, -, -, -⟩ := rescale_isFiniteEnergyCurve H hH J hJ Hp hHpo v hvfe
        (z₀ (ψ j)) (t (ψ j)) (htpos _) (c j) (hcpos j)
      obtain ⟨h1, h2, h3, h4⟩ := h0
      have hpre : ball (0 : ℂ) (ρ' j) ⊆ {ξ | z₀ (ψ j) + t (ψ j) • ξ ∈ Hp} :=
        fun ξ hξ => hinHp j ξ (mem_ball_zero_iff.1 hξ)
      exact ⟨h1.mono hpre, fun ξ hξ => h2 ξ (hpre hξ), fun ξ hξ => h3 ξ (hpre hξ),
        lt_of_le_of_lt (gbb2_energy_mono H _ hpre) h4⟩
    have hvC : ∀ j, energy H (ball 0 (ρ' j)) (v' j) ≤ ENNReal.ofReal Cn := fun j =>
      hen (ψ j) _ (c j) (hcpos j) _ fun ξ hξ => hinHp j ξ (mem_ball_zero_iff.1 hξ)
    have hvgrad : ∀ j, ∀ ξ ∈ ball (0 : ℂ) (ρ' j), gradNorm H (v' j) ξ ≤ 2 := by
      intro j ξ hξ
      rw [hgr (ψ j) _ (c j) (hcpos j) ξ (hinHp j ξ (mem_ball_zero_iff.1 hξ))]
      exact (hinB j ξ (mem_ball_zero_iff.1 hξ)).2.1
    have h0ρ : ∀ j, ‖(0 : ℂ)‖ < ρ' j := fun j => by
      rw [norm_zero]; exact lt_min (hρpos _) (hdpos j)
    have hva0 : ∀ j, aCoord H (v' j 0) = 0 := by
      intro j
      obtain ⟨-, hA', -, -⟩ := rescale_isFiniteEnergyCurve H hH J hJ Hp hHpo v hvfe
        (z₀ (ψ j)) (t (ψ j)) (htpos _) (c j) (hcpos j)
      show aCoord H (c j • v (z₀ (ψ j) + t (ψ j) • (0 : ℂ))) = 0
      rw [hA' 0 (hinHp j 0 (h0ρ j))]
      simp only [smul_zero, add_zero, hc, Real.log_exp]
      ring
    have hvg0 : ∀ j, gradNorm H (v' j) 0 = 1 := by
      intro j
      rw [hgr (ψ j) _ (c j) (hcpos j) 0 (hinHp j 0 (h0ρ j)), smul_zero, add_zero]
      exact htG _
    obtain ⟨φ, hφ, W, hW, hnc, -, hlim⟩ :=
      exists_plane_of_gradNorm_le H hH J hJ v' ρ' hρ'inf hvfe' Cn hvC hvgrad hva0 hvg0
    have hzero : ∀ R' : ℝ, dlambdaEnergy H (ball 0 R') W = 0 := by
      intro R'
      refine le_antisymm ((hlim R').trans ?_) bot_le
      have hev : ∀ᶠ j in atTop, dlambdaEnergy H (ball 0 R') (v' (φ j)) ≤
          dlambdaEnergy H (Hp ∩ ball 0 (3 * s (ψ (φ j)) / 2)) v := by
        filter_upwards [(hρ'inf.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop R')]
          with j hj
        refine hdl (ψ (φ j)) _ (c (φ j)) (hcpos _) _ fun ξ hξ => ?_
        have hξ' : ‖ξ‖ < ρ' (φ j) := lt_of_lt_of_le (mem_ball_zero_iff.1 hξ) hj
        exact ⟨hinHp _ ξ hξ', hin3 _ _ (hinB _ ξ hξ').2.2⟩
      have ht' := htail.comp (hψt.comp hφ.tendsto_atTop)
      calc liminf (fun j => dlambdaEnergy H (ball 0 R') (v' (φ j))) atTop
          ≤ liminf (fun j => dlambdaEnergy H (Hp ∩ ball 0 (3 * s (ψ (φ j)) / 2)) v) atTop :=
            liminf_le_liminf hev
        _ = 0 := ht'.liminf_eq
    exact (dlambdaEnergy_pos_of_plane H hH J hJ W hW hnc).ne'
      (dlambdaEnergy_univ_eq_zero_of_ball H W hzero)

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `‖I + w‖² - ‖I - w‖² = 4 Im w`. -/
theorem gbb2_normSq_diff (w : ℂ) :
    ‖Complex.I + w‖ ^ 2 - ‖Complex.I - w‖ ^ 2 = 4 * w.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im]
  ring

/-- Gradient bound at a boundary puncture, local form. -/
theorem exists_norm_sub_one_mul_gradNorm_le_local_boundary_puncture_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r → ‖z - 1‖ * gradNorm H u z ≤ C := by
  classical
  obtain ⟨hAC, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set m : ℂ → ℂ := fun w => (Complex.I - w) / (Complex.I + w) with hm
  set Hc : Set ℂ := {z : ℂ | 0 ≤ z.im} with hHc
  set Hp : Set ℂ := {z : ℂ | 0 < z.im} ∩ ball 0 (r / 2) with hHp
  set Dl : Set ℂ := (closedBall 0 1 ∩ ball 1 r) \ {1} with hDl
  have hHpo : IsOpen Hp := (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hden : ∀ w : ℂ, 0 ≤ w.im → Complex.I + w ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hnI : ∀ w : ℂ, 0 ≤ w.im → 0 < ‖Complex.I + w‖ := fun w hw => norm_pos_iff.2 (hden w hw)
  have hmn : ∀ w : ℂ, 0 ≤ w.im → ‖m w‖ = ‖Complex.I - w‖ / ‖Complex.I + w‖ := fun w _ => by
    simp only [hm, norm_div]
  have hmle : ∀ w : ℂ, 0 ≤ w.im → ‖m w‖ ≤ 1 := fun w hw => by
    rw [hmn w hw, div_le_one (hnI w hw)]
    have h := gbb2_normSq_diff w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmlt : ∀ w : ℂ, 0 < w.im → ‖m w‖ < 1 := fun w hw => by
    rw [hmn w hw.le, div_lt_one (hnI w hw.le)]
    have h := gbb2_normSq_diff w
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmne : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → m w ≠ 1 := fun w hw hw0 h => by
    rw [hm, div_eq_one_iff_eq (hden w hw)] at h
    apply hw0
    linear_combination (-(1 : ℂ) / 2) * h
  have hm1 : ∀ w : ℂ, 0 ≤ w.im → ‖m w - 1‖ ≤ 2 * ‖w‖ := fun w hw => by
    have hI1 : 1 ≤ ‖Complex.I + w‖ := by
      have h := Complex.abs_im_le_norm (Complex.I + w)
      simp only [Complex.add_im, Complex.I_im] at h
      rw [abs_of_pos (by linarith)] at h; linarith
    have he1 : m w - 1 = -2 * w / (Complex.I + w) := by
      simp only [hm]; field_simp [hden w hw]; ring
    rw [he1, norm_div, norm_mul, norm_neg]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, div_le_iff₀ (hnI w hw)]
    nlinarith [norm_nonneg w]
  have hmB : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < r / 2 → m w ∈ ball (1 : ℂ) r := fun w hw hwr => by
    rw [mem_ball, dist_eq_norm]; linarith [hm1 w hw]
  have hmD : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < r / 2 → w ≠ 0 → m w ∈ Dl := fun w hw hwr hw0 =>
    ⟨⟨mem_closedBall_zero_iff.2 (hmle w hw), hmB w hw hwr⟩, hmne w hw hw0⟩
  have hmdiff : ∀ w : ℂ, 0 ≤ w.im → HasDerivAt m
      ((-1 * (Complex.I + w) - (Complex.I - w) * 1) / (Complex.I + w) ^ 2) w := fun w hw => by
    have h1 : HasDerivAt (fun x : ℂ => Complex.I - x) (-1) w := by
      exact ((hasDerivAt_const w Complex.I).sub (hasDerivAt_id' w)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℂ => Complex.I + x) 1 w := by
      exact ((hasDerivAt_const w Complex.I).add (hasDerivAt_id' w)).congr_deriv (by ring)
    exact h1.div h2 (hden w hw)
  -- the transferred map
  set v : ℂ → V 1 := fun w => u (m w) with hv
  have hmcd : ContDiffOn ℝ ∞ m Hc := by
    have h : ContDiffOn ℂ ∞ m Hc :=
      (contDiffOn_const.sub contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
        fun w hw => hden w hw
    exact h.restrict_scalars ℝ
  have hvs : ContDiffOn ℝ ∞ v (({z : ℂ | 0 ≤ z.im} ∩ ball 0 (r / 2)) \ {0}) :=
    hu.comp (hmcd.mono fun w hw => hw.1.1) fun w hw =>
      hmD w hw.1.1 (mem_ball_zero_iff.1 hw.1.2) hw.2
  have hv0 : ∀ w ∈ (({z : ℂ | 0 ≤ z.im} ∩ ball 0 (r / 2)) \ {0}), v w ≠ 0 := fun w hw =>
    hu₀ _ (hmD w hw.1.1 (mem_ball_zero_iff.1 hw.1.2) hw.2)
  have hballD : ball (0 : ℂ) 1 ∩ ball 1 r ⊆ Dl := fun z hz =>
    ⟨⟨ball_subset_closedBall hz.1, hz.2⟩, fun h => by
      rw [Set.mem_singleton_iff] at h; have := hz.1; rw [h] at this; simp at this⟩
  have hmP : ∀ w ∈ Hp, m w ∈ ball (0 : ℂ) 1 ∩ ball 1 r := fun w hw =>
    ⟨mem_ball_zero_iff.2 (hmlt w hw.1), hmB w (le_of_lt hw.1) (mem_ball_zero_iff.1 hw.2)⟩
  have hvhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) Hp v :=
    isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) (ball 0 1 ∩ ball 1 r) Hp u hhol
      (fun z hz => hAC.2.2 (u z) (hu₀ z (hballD hz))) m
      (fun w hw => ⟨(hmdiff w (le_of_lt hw.1)).differentiableAt, hmP w hw⟩)
  have hBo : IsOpen (ball (0 : ℂ) 1 ∩ ball 1 r) := isOpen_ball.inter isOpen_ball
  have hdA : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 r,
      DifferentiableAt ℝ (fun y => aCoord H (u y)) z := by
    intro z hz
    have h := (haCs.comp hu fun y hy => hu₀ y hy).differentiableOn (by simp)
    exact (h z (hballD hz)).differentiableAt
      (Filter.mem_of_superset (hBo.mem_nhds hz) hballD)
  have hdP : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 r,
      DifferentiableAt ℝ (fun y => proj H (u y)) z := by
    intro z hz
    have h := (hprojs.comp hu fun y hy => hu₀ y hy).differentiableOn (by simp)
    exact (h z (hballD hz)).differentiableAt
      (Filter.mem_of_superset (hBo.mem_nhds hz) hballD)
  have hminj : Set.InjOn m Hp := by
    intro w₁ hw₁ w₂ hw₂ h
    have h1 := hden w₁ (le_of_lt hw₁.1)
    have h2 := hden w₂ (le_of_lt hw₂.1)
    simp only [hm] at h
    rw [div_eq_div_iff h1 h2] at h
    have : (2 * Complex.I) * (w₂ - w₁) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h3 | h3
    · simp at h3
    · exact (sub_eq_zero.1 h3).symm
  have hvE : energy H Hp v < ⊤ := by
    have h := (energy_comp_of_injOn H u m Hp hHpo.measurableSet
      (fun w hw => (hmdiff w (le_of_lt hw.1)).differentiableAt) hminj
      (fun w hw => hdA _ (hmP w hw))
      (fun w hw => hdP _ (hmP w hw))).1
    rw [h]
    refine lt_of_le_of_lt (gbb2_energy_mono H u ?_) hE
    rintro _ ⟨w, hw, rfl⟩
    exact hmP w hw
  have hvb : ∀ x : ℝ, x ≠ 0 → |x| < r / 2 → v x ∈ e '' K := by
    intro x hx hxr
    have hxim : (0 : ℝ) ≤ (x : ℂ).im := by simp
    refine hb _ ⟨?_, hmB _ hxim (by rwa [Complex.norm_real, Real.norm_eq_abs])⟩
      (hmne _ hxim (by exact_mod_cast hx))
    rw [mem_sphere_zero_iff_norm, hmn _ hxim, div_eq_one_iff_eq (hnI _ hxim).ne']
    have h := gbb2_normSq_diff (x : ℂ)
    simp only [Complex.ofReal_im, mul_zero, sub_eq_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.symm
  obtain ⟨r₀, hr₀, C, hC⟩ := gbb2_gcore H hH J hJ e ρ he K hK hKρ hK₀ (r / 2) (by positivity)
    v hvs hv0 hvhol hvE hvb
  refine ⟨min (min r₀ 1) r, lt_min (lt_min hr₀ one_pos) hr, 2 * |C|, fun z hz hzr => ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hr1 : ‖z - 1‖ < 1 := lt_of_lt_of_le hzr ((min_le_left _ _).trans (min_le_right _ _))
  have hzr' : ‖z - 1‖ < r := lt_of_lt_of_le hzr (min_le_right _ _)
  have hzB : z ∈ ball (0 : ℂ) 1 ∩ ball 1 r := ⟨hz, by rwa [mem_ball, dist_eq_norm]⟩
  have h1z : (1 : ℂ) + z ≠ 0 := fun h => by
    have : z = -1 := by linear_combination h
    rw [this] at hr1; norm_num at hr1
  set w : ℂ := Complex.I * (1 - z) / (1 + z) with hwdef
  have hIw : Complex.I + w = 2 * Complex.I / (1 + z) := by
    rw [hwdef]; field_simp; ring
  have hmw : m w = z := by
    have hIw0 : Complex.I + w ≠ 0 := by
      rw [hIw]; exact div_ne_zero (by simp) h1z
    simp only [hm]
    rw [div_eq_iff hIw0, hIw, hwdef]
    field_simp
    ring
  have hwim : 0 < w.im := by
    have h := gbb2_normSq_diff w
    by_contra hc
    push_neg at hc
    have hle : ‖Complex.I + w‖ ≤ ‖Complex.I - w‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
    have hIw0 : 0 < ‖Complex.I + w‖ := by
      rw [hIw, norm_div]; exact div_pos (by simp) (norm_pos_iff.2 h1z)
    have : ‖m w‖ ≥ 1 := by
      simp only [hm, norm_div]; rw [ge_iff_le, le_div_iff₀ hIw0, one_mul]; exact hle
    rw [hmw] at this; linarith
  have h1zn : 1 ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (2 : ℂ) (1 - z)
    have e2 : (2 : ℂ) - (1 - z) = 1 + z := by ring
    rw [e2] at h
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_sub_rev] at hr1
    linarith
  have hwn : ‖w‖ ≤ ‖z - 1‖ := by
    rw [hwdef, norm_div, norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
    exact div_le_self (norm_nonneg _) h1zn
  have hwr : ‖w‖ < r₀ := lt_of_le_of_lt hwn
    (lt_of_lt_of_le hzr ((min_le_left _ _).trans (min_le_left _ _)))
  have hwI : ‖w + Complex.I‖ ≤ 2 := by
    have := norm_add_le w Complex.I
    rw [Complex.norm_I] at this
    linarith
  -- gradient identity
  have hderiv : deriv m w = -2 * Complex.I / (Complex.I + w) ^ 2 := by
    rw [(hmdiff w hwim.le).deriv]; ring
  have hg := gradNorm_comp_of_differentiableAt H u m w
    (hmdiff w hwim.le).differentiableAt (hdA _ (by rw [hmw]; exact hzB))
    (hdP _ (by rw [hmw]; exact hzB))
  rw [hmw] at hg
  have hz1e : z - 1 = -2 * w / (Complex.I + w) := by
    rw [← hmw]; simp only [hm]; field_simp [hden w hwim.le]; ring
  have hnIw := hnI w hwim.le
  have key : ‖z - 1‖ * gradNorm H u z = ‖w + Complex.I‖ * (‖w‖ * gradNorm H v w) := by
    have hgv : gradNorm H v w = ‖deriv m w‖ * gradNorm H u z := hg
    rw [hgv, hderiv, hz1e, add_comm w Complex.I]
    simp only [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_I]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    field_simp
  rw [key]
  have hgn : 0 ≤ ‖w‖ * gradNorm H v w :=
    mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hCw : ‖w‖ * gradNorm H v w ≤ |C| := (hC w hwim hwr).trans (le_abs_self C)
  calc ‖w + Complex.I‖ * (‖w‖ * gradNorm H v w) ≤ 2 * |C| :=
        mul_le_mul hwI hCw hgn (by norm_num)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s → ‖z - 1‖ * gradNorm H u z ≤ C :=
  exists_norm_sub_one_mul_gradNorm_le_local_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ r hr u hu hu₀ hhol hE hb
