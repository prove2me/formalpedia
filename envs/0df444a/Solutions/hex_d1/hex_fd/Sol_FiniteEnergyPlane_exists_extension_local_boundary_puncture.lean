-- Prove2me | solution 1 for FiniteEnergyPlane.exists_extension_local_boundary_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T15:43:28.677694+00:00
-- url     : https://prove2.me/submissions/fedc7584-6ad7-4f2c-aaa7-10876ac6d2d6

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_d4.hex_6e.Thm_FiniteEnergyPlane_exists_norm_sub_one_mul_gradNorm_le_local_boundary_puncture
import Theorems.hex_b1.hex_f9.Thm_FiniteEnergyPlane_exists_tendsto_local_boundary_puncture
import Theorems.hex_54.hex_c7.Thm_FiniteEnergyPlane_contDiffOn_of_continuousOn_local_boundary_puncture
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem gbb2_energyDensity_congr (H : V 1 → ℝ) (φ : ℝ → ℝ) {u v : ℂ → V 1} {z : ℂ}
    (h : v =ᶠ[𝓝 z] u) : energyDensity H φ v z = energyDensity H φ u z := by
  have ha : (fun z => aCoord H (v z)) =ᶠ[𝓝 z] (fun z => aCoord H (u z)) :=
    h.mono fun w hw => by simp only [hw]
  have hw : (fun z => proj H (v z)) =ᶠ[𝓝 z] (fun z => proj H (u z)) :=
    h.mono fun w hw => by simp only [hw]
  simp only [energyDensity, ds, dt]
  rw [ha.fderiv_eq, hw.fderiv_eq, h.eq_of_nhds]

theorem gbb2_gradNorm_congr (H : V 1 → ℝ) {u v : ℂ → V 1} {z : ℂ}
    (h : v =ᶠ[𝓝 z] u) : gradNorm H v z = gradNorm H u z := by
  have ha : (fun z => aCoord H (v z)) =ᶠ[𝓝 z] (fun z => aCoord H (u z)) :=
    h.mono fun w hw => by simp only [hw]
  have hw : (fun z => proj H (v z)) =ᶠ[𝓝 z] (fun z => proj H (u z)) :=
    h.mono fun w hw => by simp only [hw]
  simp only [gradNorm]
  rw [ha.fderiv_eq, hw.fderiv_eq]

theorem gbb2_norm_ccwLoop_one (s : ℝ) : ‖ccwLoop 1 s‖ = 1 := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [Complex.norm_exp_ofReal_mul_I]

/-- The local removable boundary puncture theorem at the puncture `1`. -/
theorem gbb2_at_one (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K) :
    ∃ s : ℝ, 0 < s ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ ball 1 s) ∧
      ∀ z, z ≠ 1 → w z = u z := by
  classical
  have hG := exists_norm_sub_one_mul_gradNorm_le_local_boundary_puncture H hH J hJ e ρ he K hK
    hKρ hK₀ r hr u hu hu₀ hhol hE hb
  obtain ⟨x₀, hx₀K, hx₀⟩ := exists_tendsto_local_boundary_puncture H hH J hJ e ρ he K hK hKρ hK₀
    r hr u hu hu₀ hhol hE hb hG
  set Dl : Set ℂ := (closedBall 0 1 ∩ ball 1 r) \ {1} with hDl
  set w : ℂ → V 1 := Function.update u 1 x₀ with hw
  have hwD : ∀ z : ℂ, z ≠ 1 → w z = u z := fun z hz => Function.update_of_ne hz _ _
  have hne : ∀ z : ℂ, z ≠ 1 → w =ᶠ[𝓝 z] u := fun z hz =>
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hz)
      (fun y hy => Function.update_of_ne hy _ _)
  have hball1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 1 := by
    intro z hz h1
    subst h1
    simp at hz
  have hws : ContDiffOn ℝ ∞ w Dl := hu.congr fun z hz => hwD z hz.2
  have hcont : ContinuousOn w (closedBall 0 1 ∩ ball 1 r) := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1
      refine (continuousWithinAt_update_same.2 ?_)
      exact hx₀.mono_left (nhdsWithin_mono _ fun y hy => ⟨hy.1.1, hy.2⟩)
    · have hzD : z ∈ Dl := ⟨hz, h1⟩
      have hcw : ContinuousWithinAt w Dl z := hws.continuousOn z hzD
      refine hcw.mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨{1}ᶜ, isOpen_compl_singleton, h1, fun y hy => ⟨hy.2, hy.1⟩⟩
  have hwhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) w := by
    intro z hz
    obtain ⟨hd, hdb⟩ := hhol z hz
    have hev := hne z (hball1 z hz.1)
    refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact hdb
  have hwE : energy H (ball 0 1 ∩ ball 1 r) w < ⊤ := by
    have : energy H (ball 0 1 ∩ ball 1 r) w = energy H (ball 0 1 ∩ ball 1 r) u := by
      unfold energy
      refine iSup_congr fun φ => iSup_congr fun _ => ?_
      refine setLIntegral_congr_fun (isOpen_ball.inter isOpen_ball).measurableSet (fun z hz => ?_)
      rw [gbb2_energyDensity_congr H φ (hne z (hball1 z hz.1))]
    rw [this]; exact hE
  have hwb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, w z ∈ e '' K := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1; simpa [hw] using hx₀K
    · rw [hwD z h1]; exact hb z hz h1
  have hwG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H w z ≤ C := by
    obtain ⟨s, hs, C, hC⟩ := hG
    refine ⟨s, hs, C, fun z hz hzs => ?_⟩
    rw [gbb2_gradNorm_congr H (hne z (hball1 z hz))]
    exact hC z hz hzs
  have hw₀ : ∀ z ∈ Dl, w z ≠ 0 := fun z hz => by rw [hwD z hz.2]; exact hu₀ z hz
  obtain ⟨s, hs, hsm⟩ := contDiffOn_of_continuousOn_local_boundary_puncture H hH J hJ e ρ he K hK
    hKρ hK₀ r hr w hws hw₀ hwhol hwE hwb hcont hwG
  exact ⟨s, hs, w, hsm, hwD⟩

/-- Hofer (1993), Theorem 32, near a single boundary point. -/
theorem exists_extension_local_boundary_puncture_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (t₀ r : ℝ) (hr : 0 < r) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}))
    (hv₀ : ∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v)
    (hE : energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ ∃ w : ℂ → V 1,
      ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ closedBall (ccwLoop 1 t₀) s) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall (ccwLoop 1 t₀) s, z ≠ ccwLoop 1 t₀ → w z = v z := by
  classical
  obtain ⟨hAC, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set c : ℂ := ccwLoop 1 t₀ with hcdef
  have hc1 : ‖c‖ = 1 := gbb2_norm_ccwLoop_one t₀
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc1; exact zero_ne_one hc1
  have hnc : ∀ z : ℂ, ‖c * z‖ = ‖z‖ := fun z => by rw [norm_mul, hc1, one_mul]
  have hnc1 : ∀ z : ℂ, ‖c * z - c‖ = ‖z - 1‖ := fun z => by
    rw [show c * z - c = c * (z - 1) by ring, hnc]
  have hcball : ∀ {z : ℂ} {s : ℝ}, z ∈ ball (1 : ℂ) s ↔ c * z ∈ ball c s := fun {z s} => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, hnc1]
  have hcne : ∀ {z : ℂ}, z ≠ 1 ↔ c * z ≠ c := fun {z} => by
    constructor
    · intro h h'; apply h; exact mul_left_cancel₀ hc0 (h'.trans (mul_one c).symm)
    · intro h h'; apply h; rw [h', mul_one]
  set Dc : Set ℂ := (closedBall 0 1 ∩ ball c r) \ {c} with hDc
  set D1 : Set ℂ := (closedBall 0 1 ∩ ball 1 r) \ {1} with hD1
  have hmapD : ∀ z ∈ D1, c * z ∈ Dc := fun z hz =>
    ⟨⟨by rw [mem_closedBall_zero_iff, hnc]; exact mem_closedBall_zero_iff.1 hz.1.1,
      hcball.1 hz.1.2⟩, fun h => hcne.1 hz.2 h⟩
  have hBo : IsOpen (ball (0 : ℂ) 1 ∩ ball c r) := isOpen_ball.inter isOpen_ball
  have hBD : ball (0 : ℂ) 1 ∩ ball c r ⊆ Dc := fun z hz =>
    ⟨⟨ball_subset_closedBall hz.1, hz.2⟩, fun h => by
      rw [Set.mem_singleton_iff] at h
      have := mem_ball_zero_iff.1 hz.1; rw [h, hc1] at this; exact lt_irrefl _ this⟩
  have hmapB : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 r, c * z ∈ ball (0 : ℂ) 1 ∩ ball c r := fun z hz =>
    ⟨by rw [mem_ball_zero_iff, hnc]; exact mem_ball_zero_iff.1 hz.1, hcball.1 hz.2⟩
  have hmul : ContDiff ℝ ∞ (fun z : ℂ => c * z) :=
    (contDiff_const.mul contDiff_id : ContDiff ℂ ∞ (fun z : ℂ => c * z)).restrict_scalars ℝ
  set u : ℂ → V 1 := fun z => v (c * z) with hudef
  have hu : ContDiffOn ℝ ∞ u D1 := hv.comp hmul.contDiffOn hmapD
  have hu₀ : ∀ z ∈ D1, u z ≠ 0 := fun z hz => hv₀ _ (hmapD z hz)
  have huhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u :=
    isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) (ball 0 1 ∩ ball c r)
      (ball 0 1 ∩ ball 1 r) v hhol (fun z hz => hAC.2.2 (v z) (hv₀ z (hBD hz))) _
      (fun z hz => ⟨(differentiableAt_id.const_mul c), hmapB z hz⟩)
  have hdA : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball c r, DifferentiableAt ℝ (fun y => aCoord H (v y)) z := by
    intro z hz
    have h := (haCs.comp hv fun y hy => hv₀ y hy).differentiableOn (by simp)
    exact (h z (hBD hz)).differentiableAt (Filter.mem_of_superset (hBo.mem_nhds hz) hBD)
  have hdP : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball c r, DifferentiableAt ℝ (fun y => proj H (v y)) z := by
    intro z hz
    have h := (hprojs.comp hv fun y hy => hv₀ y hy).differentiableOn (by simp)
    exact (h z (hBD hz)).differentiableAt (Filter.mem_of_superset (hBo.mem_nhds hz) hBD)
  have huE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤ := by
    have h := (energy_comp_of_injOn H v (fun z => c * z) (ball 0 1 ∩ ball 1 r)
      (isOpen_ball.inter isOpen_ball).measurableSet
      (fun z _ => differentiableAt_id.const_mul c)
      (fun z₁ _ z₂ _ h => mul_left_cancel₀ hc0 h)
      (fun z hz => hdA _ (hmapB z hz)) (fun z hz => hdP _ (hmapB z hz))).1
    rw [h]
    refine lt_of_le_of_lt ?_ hE
    unfold energy
    refine iSup₂_mono fun φ _ => lintegral_mono_set ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hmapB z hz
  have hub : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K := by
    intro z hz hz1
    refine hb _ ⟨?_, hcball.1 hz.2⟩ (hcne.1 hz1)
    rw [mem_sphere_zero_iff_norm, hnc]; exact mem_sphere_zero_iff_norm.1 hz.1
  obtain ⟨s, hs, w, hwsm, hweq⟩ := gbb2_at_one H hH J hJ e ρ he K hK hKρ hK₀ r hr u hu hu₀
    huhol huE hub
  -- rotate back
  set s' : ℝ := min (s / 2) (r / 2) with hs'
  have hs'0 : 0 < s' := lt_min (by positivity) (by positivity)
  have hs's : s' < s := by have := min_le_left (s / 2) (r / 2); linarith
  have hs'r : s' < r := by have := min_le_right (s / 2) (r / 2); linarith
  have hinv : ∀ z : ℂ, c * (c⁻¹ * z) = z := fun z => by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  have hmulinv : ContDiff ℝ ∞ (fun z : ℂ => c⁻¹ * z) :=
    (contDiff_const.mul contDiff_id : ContDiff ℂ ∞ (fun z : ℂ => c⁻¹ * z)).restrict_scalars ℝ
  have hmapS : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall c s',
      c⁻¹ * z ∈ closedBall (0 : ℂ) 1 ∩ ball 1 s := by
    intro z hz
    have hn : ‖c * (c⁻¹ * z)‖ = ‖c⁻¹ * z‖ := hnc _
    have hn1 : ‖c * (c⁻¹ * z) - c‖ = ‖c⁻¹ * z - 1‖ := hnc1 _
    rw [hinv] at hn hn1
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← hn]; exact mem_closedBall_zero_iff.1 hz.1
    · rw [mem_ball, dist_eq_norm, ← hn1, ← dist_eq_norm]
      exact lt_of_le_of_lt (mem_closedBall.1 hz.2) hs's
  refine ⟨s', hs'0, hs'r, fun z => w (c⁻¹ * z), hwsm.comp hmulinv.contDiffOn hmapS, ?_⟩
  intro z hz hzc
  have hne1 : c⁻¹ * z ≠ 1 := fun h => hzc (by rw [← hinv z, h, mul_one])
  show w (c⁻¹ * z) = v z
  rw [hweq _ hne1]
  show v (c * (c⁻¹ * z)) = v z
  rw [hinv]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (t₀ r : ℝ) (hr : 0 < r) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}))
    (hv₀ : ∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v)
    (hE : energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ ∃ w : ℂ → V 1,
      ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ closedBall (ccwLoop 1 t₀) s) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall (ccwLoop 1 t₀) s, z ≠ ccwLoop 1 t₀ → w z = v z :=
  exists_extension_local_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ t₀ r hr v hv hv₀ hhol hE hb
