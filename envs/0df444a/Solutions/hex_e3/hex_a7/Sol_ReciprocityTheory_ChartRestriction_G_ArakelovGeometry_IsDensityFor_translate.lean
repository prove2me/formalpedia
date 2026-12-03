-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.IsDensityFor.translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:21:32.181864+00:00
-- url     : https://prove2.me/submissions/5e1390d2-030a-4a92-a78b-6d30750017b3

import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
import Definitions.hex_59.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamStA
import Definitions.hex_2e.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamStB
import Definitions.hex_01.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamSt
import Theorems.hex_d6.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaap_measurableSet_pts
import Theorems.hex_5f.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaap_mem_ball_add
import Theorems.hex_68.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsParam_translate
import Theorems.hex_1e.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gaap_setLIntegral_translate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace IsDensityFor
theorem _root_.solution {P : Ideal (MvPolynomial (Ix κ) ℤ)} {μ : Measure (Ix κ → ℂ)}
    {U : Set (Fin D → ℂ)} {γ : (Fin D → ℂ) → Ix κ → ℂ} {ν : (Fin D → ℂ) → ℝ} (h : IsParam P U γ)
    (hν : IsDensityFor μ U γ ν) (y₀ : Fin D → ℂ) {ρ₀ : ℝ} (hball : Metric.ball y₀ ρ₀ ⊆ U) :
    IsDensityFor μ (Metric.ball 0 ρ₀) (fun y => γ (y₀ + y)) fun y => ν (y₀ + y) := by
  obtain ⟨hνc, hνpos, hνint⟩ := hν
  have hmaps : ∀ y ∈ Metric.ball (0 : Fin D → ℂ) ρ₀, y₀ + y ∈ U := fun y hy =>
    hball (gaap_mem_ball_add.2 hy)
  refine ⟨hνc.comp (contDiffOn_const.add contDiffOn_id) (fun y hy => hmaps y hy),
    fun y hy => hνpos _ (hmaps y hy), ?_⟩
  intro g hg hg0 hgnn
  obtain ⟨_, _, _, O', q', hO', -, hO'eq, -, -⟩ := h.translate y₀ hball
  obtain ⟨hU, _, _, O, q, _, _, hOeq, hsc, hqγ⟩ := h
  have hγO : ∀ y ∈ U, γ y ∈ O := fun y hy => by
    have : γ y ∈ coneOver U γ := ⟨y, hy, 1, one_ne_zero, (one_smul ℂ _).symm⟩
    rw [← hOeq] at this
    exact this.1
  set S := coneOver (Metric.ball (0 : Fin D → ℂ) ρ₀) (fun y => γ (y₀ + y)) with hSdef
  have hSm : MeasurableSet S := by
    rw [← hO'eq]
    exact hO'.measurableSet.inter (gaap_measurableSet_pts P)
  have hSsub : S ⊆ coneOver U γ := by
    rintro z ⟨y, hy, c, hc, rfl⟩
    exact ⟨y₀ + y, hmaps y hy, c, hc, rfl⟩
  have hSsmul : ∀ (c : ℂ) (z : Ix κ → ℂ), c ≠ 0 → (c • z ∈ S ↔ z ∈ S) := by
    intro c z hc
    constructor
    · rintro ⟨y, hy, c', hc', he⟩
      refine ⟨y, hy, c⁻¹ * c', mul_ne_zero (inv_ne_zero hc) hc', ?_⟩
      rw [mul_smul, ← he, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rintro ⟨y, hy, c', hc', rfl⟩
      exact ⟨y, hy, c * c', mul_ne_zero hc hc', by rw [mul_smul]⟩
  have hγS : ∀ y ∈ U, (γ y ∈ S ↔ y ∈ Metric.ball y₀ ρ₀) := by
    intro y hyU
    constructor
    · rintro ⟨y', hy', c, hc, he⟩
      have h1 : q (γ y) = y₀ + y' := by
        rw [he, (hsc _ (hγO _ (hmaps y' hy')) c hc).2, hqγ _ (hmaps y' hy')]
      rw [hqγ y hyU] at h1
      rw [h1]
      exact gaap_mem_ball_add.2 hy'
    · intro hy
      refine ⟨y - y₀, ?_, 1, one_ne_zero, ?_⟩
      · rw [← gaap_mem_ball_add (y₀ := y₀), add_sub_cancel]
        exact hy
      · simp
  have key := hνint (S.indicator g) (hg.indicator hSm)
    (fun c z hc => by
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((hSsmul c z hc).2 hz), hg0 c z hc]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h' => hz ((hSsmul c z hc).1 h'))])
    (fun z => Set.indicator_nonneg (fun z _ => hgnn z) z)
  have hL : ∫⁻ z in coneOver U γ, ENNReal.ofReal (S.indicator g z) ∂μ =
      ∫⁻ z in S, ENNReal.ofReal (g z) ∂μ := by
    have : (fun z => ENNReal.ofReal (S.indicator g z)) = S.indicator (fun z => ENNReal.ofReal (g z)) := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    rw [this, setLIntegral_indicator hSm, Set.inter_eq_left.2 hSsub]
  have hR : ∫⁻ y in U, ENNReal.ofReal (S.indicator g (γ y) * ν y) =
      ∫⁻ y in Metric.ball y₀ ρ₀, ENNReal.ofReal (g (γ y) * ν y) := by
    rw [← Set.inter_eq_left.2 hball, ← setLIntegral_indicator Metric.isOpen_ball.measurableSet]
    refine setLIntegral_congr_fun hU.measurableSet (fun y hyU => ?_)
    by_cases hy : y ∈ Metric.ball y₀ ρ₀
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hγS y hyU).2 hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h' => hy ((hγS y hyU).1 h'))]
      simp
  rw [← hL, key, hR]
  exact (gaap_setLIntegral_translate y₀ ρ₀ (fun y => ENNReal.ofReal (g (γ y) * ν y))).symm
end IsDensityFor
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
