-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBK.GermBlockL2.propG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:51:22.317188+00:00
-- url     : https://prove2.me/submissions/001922a0-9b38-4719-847f-a7bfb81b79f1

import Definitions.hex_23.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRealisation
import Definitions.hex_44.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermFibreKernels
import Theorems.hex_1c.hex_c7.Thm_Formalism_FourierDecayAlt_P_PBK_eventually_ne_cocompact
import Theorems.hex_d2.hex_76.Thm_Formalism_FourierDecayAlt_P_PBK_GermBlockL2_tendsto_rem
import Theorems.hex_47.hex_93.Thm_Formalism_FourierDecayAlt_P_PBK_blockPSD_gramL
import Theorems.hex_63.hex_56.Thm_Formalism_FourierDecayAlt_P_PBK_integrable_inner_of_memLp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type} {μ : Measure ℂ} {Y : Finset ι} {U A : ι × ℂ → ℂ → H} {N : ℂ → ι → ι → ℂ}
namespace Formalism.FourierDecayAlt.P.PBK
namespace GermBlockL2
theorem _root_.solution [IsFiniteMeasureOnCompacts μ] [NullSingletonClass μ] (hG : GermBlockL2 μ Y U A N) :
    (∀ Xs : Finset ℂ, (∀ x ∈ Xs, x ≠ 0) →
      KB.BlockPSD (Y ×ˢ Xs) (Y ×ˢ Xs) (gramL μ U U) (gramL μ U A) (gramL μ A A)) ∧
    (∃ B' : ℝ, ∀ h ∈ Y, ∀ x : ℂ, x ≠ 0 → ‖gramL μ A A (h, x) (h, x)‖ ≤ B') ∧
    ∀ h ∈ Y, ∀ h' ∈ Y, ∀ σ : ℂ,
      Tendsto (fun x => gramL μ A A (h, x) (h', x + σ)) (cocompact ℂ) (𝓝 (N σ h h')) ∧
      Tendsto (fun x => gramL μ U A (h, x) (h', x + σ)) (cocompact ℂ) (𝓝 (N σ h h')) ∧
      Tendsto (fun x => conj (gramL μ U A (h', x + σ) (h, x))) (cocompact ℂ) (𝓝 (N σ h h')) := by
  refine ⟨fun Xs hXs => blockPSD_gramL μ Y U A hG.memU hG.memA Xs hXs, ?_, ?_⟩
  · choose! ab hab hdom using hG.dom
    refine ⟨∑ h ∈ Y, ∫ D, ab h D ^ 2 ∂μ, fun h hh x hx => ?_⟩
    have hA := hG.memA h hh x hx
    have i1 : Integrable (fun D => ‖A (h, x) D‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hA.1).1 hA
    have i2 : Integrable (fun D => ab h D ^ 2) μ :=
      (memLp_two_iff_integrable_sq (hab h hh).1).1 (hab h hh)
    unfold gramL
    calc ‖∫ D, ⟪A (h, x) D, A (h, x) D⟫_ℂ ∂μ‖ ≤ ∫ D, ‖⟪A (h, x) D, A (h, x) D⟫_ℂ‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ D, ‖A (h, x) D‖ ^ 2 ∂μ := by
          congr 1
          funext D
          rw [inner_self_eq_norm_sq_to_K]
          simp
      _ ≤ ∫ D, ab h D ^ 2 ∂μ := by
          refine integral_mono_ae i1 i2 ?_
          filter_upwards [hdom h hh x hx] with D hD
          exact pow_le_pow_left₀ (norm_nonneg _) hD 2
      _ ≤ ∑ h ∈ Y, ∫ D, ab h D ^ 2 ∂μ :=
          Finset.single_le_sum (f := fun h => ∫ D, ab h D ^ 2 ∂μ)
            (fun i _ => integral_nonneg fun _ => sq_nonneg _) hh
  · intro h hh h' hh' σ
    refine ⟨hG.lim h hh h' hh' σ, ?_, ?_⟩
    · have h1 := hG.tendsto_rem hh hh' 0 σ
      simp only [add_zero] at h1
      have h2 := h1.add (hG.lim h hh h' hh' σ)
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ne_cocompact 0, eventually_ne_cocompact (-σ)] with x hx hxσ
      have hxσ' : x + σ ≠ 0 := fun h0 => hxσ (eq_neg_of_add_eq_zero_left h0)
      have i1 : Integrable (fun D => ⟪U (h, x) D - A (h, x) D, A (h', x + σ) D⟫_ℂ) μ :=
        integrable_inner_of_memLp ((hG.memU h hh x hx).sub (hG.memA h hh x hx)) (hG.memA h' hh' _ hxσ')
      have ia : Integrable (fun D => ⟪A (h, x) D, A (h', x + σ) D⟫_ℂ) μ :=
        integrable_inner_of_memLp (hG.memA h hh x hx) (hG.memA h' hh' _ hxσ')
      unfold gramL
      rw [← integral_add i1 ia]
      congr 1
      funext D
      rw [inner_sub_left]
      ring
    · have h1 := hG.tendsto_rem hh' hh σ 0
      simp only [add_zero] at h1
      have h1c := (Complex.continuous_conj.tendsto 0).comp h1
      rw [map_zero] at h1c
      have h2 := h1c.add (hG.lim h hh h' hh' σ)
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ne_cocompact 0, eventually_ne_cocompact (-σ)] with x hx hxσ
      have hxσ' : x + σ ≠ 0 := fun h0 => hxσ (eq_neg_of_add_eq_zero_left h0)
      have i1 : Integrable (fun D => ⟪U (h', x + σ) D - A (h', x + σ) D, A (h, x) D⟫_ℂ) μ :=
        integrable_inner_of_memLp ((hG.memU h' hh' _ hxσ').sub (hG.memA h' hh' _ hxσ'))
          (hG.memA h hh x hx)
      have ia : Integrable (fun D => ⟪A (h', x + σ) D, A (h, x) D⟫_ℂ) μ :=
        integrable_inner_of_memLp (hG.memA h' hh' _ hxσ') (hG.memA h hh x hx)
      have hsplit : ∫ D, ⟪U (h', x + σ) D, A (h, x) D⟫_ℂ ∂μ
          = ∫ D, ⟪U (h', x + σ) D - A (h', x + σ) D, A (h, x) D⟫_ℂ ∂μ
            + ∫ D, ⟪A (h', x + σ) D, A (h, x) D⟫_ℂ ∂μ := by
        rw [← integral_add i1 ia]
        congr 1
        funext D
        rw [inner_sub_left]
        ring
      have hswap : (starRingEnd ℂ) (∫ D, ⟪A (h', x + σ) D, A (h, x) D⟫_ℂ ∂μ)
          = ∫ D, ⟪A (h, x) D, A (h', x + σ) D⟫_ℂ ∂μ := by
        rw [← integral_conj]
        congr 1
        funext D
        exact inner_conj_symm _ _
      show (starRingEnd ℂ) (∫ D, ⟪U (h', x + σ) D - A (h', x + σ) D, A (h, x) D⟫_ℂ ∂μ)
          + ∫ D, ⟪A (h, x) D, A (h', x + σ) D⟫_ℂ ∂μ = (starRingEnd ℂ) (gramL μ U A (h', x + σ) (h, x))
      unfold gramL
      rw [hsplit, map_add, hswap]
end GermBlockL2
end Formalism.FourierDecayAlt.P.PBK
