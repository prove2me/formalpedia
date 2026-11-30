-- Prove2me | solution 1 for GlobalTheory.LogResInt.hasHoloImm_of_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:09:45.296137+00:00
-- url     : https://prove2.me/submissions/9ea4ac17-f61b-4ace-baaf-060963e17b3b

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHoloImmOfFiniteClosedCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogResInt
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section
namespace GlobalTheory.LogResInt
theorem _root_.solution {d n' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FinHolAtlas d X) (B : FinHolAtlas (n' + 1) Y) (μ : Y → X) (hμ : HoloMap B A μ)
    (V : Set Y) (T : Set X) (hVT : ∀ w' ∈ V, μ w' ∈ T) (w : Y)
    (χ : OpenPartialHomeomorph Y (Fin (n' + 1) → ℂ)) (a : Fin (n' + 1)) (hχ : IsCompatChart B χ)
    (hw : w ∈ V) (hwχ : w ∈ χ.source) (hV : V ∩ χ.source = {w' ∈ χ.source | χ w' a = 0})
    (hrank : n' ≤ Module.finrank ℂ (LinearMap.range
      (((fderiv ℂ (fun z => A.chart (chartIdx A (μ w)) (μ (χ.symm z))) (χ w) :
          (Fin (n' + 1) → ℂ) →L[ℂ] (Fin d → ℂ)) : (Fin (n' + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp
        (LinearMap.ker (LinearMap.proj a : (Fin (n' + 1) → ℂ) →ₗ[ℂ] ℂ)).subtype))) :
    HasHoloImm A T n' := by
  set j0 := chartIdx A (μ w) with hj0def
  have hj0 : μ w ∈ (A.chart j0).source := Classical.choose_spec (A.cover (μ w))
  set i0 := chartIdx B w
  have hi0 : w ∈ (B.chart i0).source := Classical.choose_spec (B.cover w)
  set F : (Fin (n' + 1) → ℂ) → (Fin d → ℂ) := fun z => A.chart j0 (μ (χ.symm z)) with hFdef
  set O : Set (Fin (n' + 1) → ℂ) :=
    χ.target ∩ χ.symm ⁻¹' ((B.chart i0).source ∩ μ ⁻¹' (A.chart j0).source) with hOdef
  have hO : IsOpen O := χ.isOpen_inter_preimage_symm
    ((B.chart i0).open_source.inter ((A.chart j0).open_source.preimage hμ.1))
  have hp0 : χ w ∈ O := ⟨χ.map_source hwχ, by simpa [χ.left_inv hwχ] using ⟨hi0, hj0⟩⟩
  have hFA : AnalyticOnNhd ℂ F O := by
    intro z hz
    have hq : AnalyticAt ℂ (B.chart i0 ∘ χ.symm) z := (hχ i0).2 z ⟨hz.1, hz.2.1⟩
    have hh : AnalyticAt ℂ (A.chart j0 ∘ μ ∘ (B.chart i0).symm) ((B.chart i0 ∘ χ.symm) z) :=
      hμ.2 i0 j0 _ ⟨(B.chart i0).map_source hz.2.1, by
        simpa [Set.mem_preimage, (B.chart i0).left_inv hz.2.1] using hz.2.2⟩
    refine (hh.comp hq).congr ?_
    filter_upwards [hO.mem_nhds hz] with z' hz'
    simp [hFdef, (B.chart i0).left_inv hz'.2.1]

  set K := LinearMap.ker (LinearMap.proj a : (Fin (n' + 1) → ℂ) →ₗ[ℂ] ℂ) with hKdef
  have hK : Module.finrank ℂ K = n' := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj a : (Fin (n' + 1) → ℂ) →ₗ[ℂ] ℂ)
    have h2 : LinearMap.range (LinearMap.proj a : (Fin (n' + 1) → ℂ) →ₗ[ℂ] ℂ) = ⊤ :=
      LinearMap.range_eq_top.2 fun c => ⟨Pi.single a c, by simp⟩
    rw [h2, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
    rw [hKdef]; omega
  let eK : (Fin n' → ℂ) ≃ₗ[ℂ] K := LinearEquiv.ofFinrankEq _ _ (by rw [hK, Module.finrank_fin_fun])
  let ι : (Fin n' → ℂ) →L[ℂ] (Fin (n' + 1) → ℂ) :=
    LinearMap.toContinuousLinearMap (K.subtype ∘ₗ eK.toLinearMap)
  have hιa : ∀ z, ι z a = 0 := fun z => (eK z).2
  have hwa : χ w a = 0 := (hV.le ⟨hw, hwχ⟩).2
  set G : (Fin n' → ℂ) → (Fin (n' + 1) → ℂ) := fun z => χ w + ι z with hGdef
  have hGc : Continuous G := continuous_const.add ι.continuous
  have hGA : ∀ z, AnalyticAt ℂ G z := fun z => analyticAt_const.add (ι.analyticAt z)
  have hGd : ∀ z, fderiv ℂ G z = ι := fun z => by
    rw [hGdef, fderiv_const_add, ContinuousLinearMap.fderiv]
  set U0 := G ⁻¹' O with hU0def
  have hU0 : IsOpen U0 := hO.preimage hGc
  have hFGA : AnalyticOnNhd ℂ (F ∘ G) U0 := fun z hz => (hFA (G z) hz).comp (hGA z)
  have hDc : ContinuousOn (fderiv ℂ (F ∘ G)) U0 := hFGA.fderiv.continuousOn
  have hD : ∀ z ∈ U0, fderiv ℂ (F ∘ G) z = (fderiv ℂ F (G z)).comp ι := fun z hz => by
    rw [fderiv_comp z ((hFA (G z) hz).differentiableAt) (hGA z).differentiableAt, hGd]

  have hG0 : G 0 = χ w := by simp [hGdef]
  have h0U0 : (0 : Fin n' → ℂ) ∈ U0 := by simp only [hU0def, Set.mem_preimage, hG0]; exact hp0
  have hinjK : Function.Injective
      (((fderiv ℂ F (χ w) : (Fin (n' + 1) → ℂ) →L[ℂ] (Fin d → ℂ)) :
        (Fin (n' + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp K.subtype) := by
    rw [← LinearMap.ker_eq_bot]
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (((fderiv ℂ F (χ w) : (Fin (n' + 1) → ℂ) →L[ℂ] (Fin d → ℂ)) :
        (Fin (n' + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp K.subtype)
    rw [hK] at h1
    have h2 : Module.finrank ℂ (LinearMap.ker (((fderiv ℂ F (χ w) :
        (Fin (n' + 1) → ℂ) →L[ℂ] (Fin d → ℂ)) : (Fin (n' + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp
        K.subtype)) = 0 := by
      have := hrank
      omega
    exact Submodule.finrank_eq_zero.1 h2
  have hinj0 : Function.Injective (fderiv ℂ (F ∘ G) 0) := by
    rw [hD 0 h0U0, hG0]
    have : ⇑((fderiv ℂ F (χ w)).comp ι) = (((fderiv ℂ F (χ w) : (Fin (n' + 1) → ℂ) →L[ℂ] (Fin d → ℂ)) :
        (Fin (n' + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)).comp K.subtype) ∘ eK := by
      funext z; rfl
    rw [this]
    exact hinjK.comp eK.injective

  set U := U0 ∩ (fderiv ℂ (F ∘ G)) ⁻¹' {L | Function.Injective L} with hUdef
  have hU : IsOpen U := hDc.isOpen_inter_preimage hU0 ContinuousLinearMap.isOpen_injective
  refine ⟨U, fun z => μ (χ.symm (G z)), j0, hU, ⟨0, h0U0, hinj0⟩, fun z hz => ⟨?_, hz.1.2.2⟩,
    fun z hz => hFGA z hz.1, fun z hz => hz.2⟩
  apply hVT
  have hGz : G z ∈ χ.target := hz.1.1
  refine (hV.ge ⟨χ.map_target hGz, ?_⟩).1
  rw [χ.right_inv hGz]
  simp [hGdef, hwa, hιa]
end GlobalTheory.LogResInt
