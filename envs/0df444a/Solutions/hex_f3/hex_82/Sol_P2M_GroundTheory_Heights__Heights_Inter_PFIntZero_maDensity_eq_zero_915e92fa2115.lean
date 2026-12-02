-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PFIntZero_maDensity_eq_zero_915e92fa2115
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:02:57.47838+00:00
-- url     : https://prove2.me/submissions/f1c75b93-552f-4154-a756-69b2795478ac

import Mathlib
import Definitions.hex_a9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFIntZero
import Definitions.hex_c6.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExMapAlt
import Definitions.hex_b4.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LeviOfRealSmulRight
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_1c.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFIntZeroMixed
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_f4.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFIntZero
import Theorems.hex_0e.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Inter_eulerDirs_finrank_2122c098d3ee
import Theorems.hex_76.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Inter_map_star_mulVec_337930c49ac6
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_fa.hex_db.Thm_P2M_GroundTheory_Heights__Heights_Inter_blocks_ne_zero_restrict_c2698d5c05ab
import Theorems.hex_b4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_Inter_mixedDisc_eq_zero_of_ker_ce0d18ed1629
import Theorems.hex_88.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Inter_mixedDisc_map_star_fe2e95513fb5
import Theorems.hex_b5.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Inter_pointFormEuler_holds_proof_c7e091d8c81d
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_41.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_coord
import Theorems.hex_c9.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Geo_osgood
import Theorems.hex_f2.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sheet_analyticAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial Matrix Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
namespace PFIntZero
theorem _root_.solution (hR : pointFormRank_holds.Statement)
    {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
    {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')} {d r : ℕ}
    {L : Fin d → HermLine ι} {L' : Fin d → HermLine ι'} (N : Fin r → HermLine ι') (hv : IsBlockMap κ v)
    (hQ : IsArithVar (imageZ v P') d) (hL : ∀ j, IsSmoothHerm (L j))
    (hLL : ∀ j, IsPullHerm κ v (L j) (L' j))
    {Ψ : (((k : K') → ι' k) → ℂ) →ₗ[ℂ] (Fin (d + r + 1) → ℂ)} {y : Fin (d + r) → ℂ}
    {w : ((k : K') → ι' k) → ℂ} {γ : (Fin (d + r) → ℂ) → (Σ k', ι' k') → ℂ} (hγ : IsSheet P' Ψ y w γ) :
    maDensity (fun j y' => Real.log ((Fin.append L' N j).h (γ y'))) y = 0 := by
  set F : (Fin (d + r) → ℂ) → (Σ k, ι k) → ℂ := fun y' p => γ y' (v p) with hF
  have hγa : AnalyticAt ℂ γ y := sheet_analyticAt osgood hγ
  have hFa : AnalyticAt ℂ F y := analyticAt_pi_iff.mpr fun p => analyticAt_coord hγa (v p)
  have hFy : ∀ k, ∃ i, F y ⟨k, i⟩ ≠ 0 := blocks_ne_zero_restrict hv hγ.2.self_of_nhds.2.1.1
  have hFQ : ∀ᶠ y' in 𝓝 y, F y' ∈ mcPts (imageZ v P') := by
    filter_upwards [hγ.2] with y' h
    refine ⟨blocks_ne_zero_restrict hv h.2.1.1, fun f hf => ?_⟩
    have h0 := h.2.1.2 _ (Ideal.mem_comap.mp hf)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_rename, eval_rename] at h0
    exact h0
  set A : Fin (d + r) → Matrix (Fin (d + r)) (Fin (d + r)) ℂ :=
    fun j => cxHessian (fun y' => Real.log ((Fin.append L' N j).h (γ y'))) y with hAdef
  have hker : ∀ k ∈ Finset.univ.map (Fin.castAddEmb r), ∀ x ∈ eulerDirs F y,
      (A k).map (starRingEnd ℂ) *ᵥ x = 0 := by
    intro k hk x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨c, hc⟩ := hx
    have hpot : (fun y' => Real.log ((Fin.append L' N (Fin.castAddEmb r j)).h (γ y'))) =
        fun y' => Real.log ((L j).h (F y')) := by
      funext y'
      rw [Fin.coe_castAddEmb, Fin.append_left, (hLL j).2]
    have h := pointFormEuler_holds.proof K ι (L j) (d + r) F y x c (hL j) hFa hFy hc
    rw [map_star_mulVec, hAdef]
    simp only
    rw [hpot, h, star_zero]
  have hmix := mixedDisc_eq_zero_of_ker (fun k => (A k).map (starRingEnd ℂ)) (eulerDirs F y) _
    (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]; exact eulerDirs_finrank hR hQ hFa hFQ) hker
  rw [mixedDisc_map_star, map_eq_zero] at hmix
  show _ * _ * (mixedDisc A).re = 0
  rw [hmix, Complex.zero_re, mul_zero]
end PFIntZero
end GroundTheory.Heights₂.Heights.Inter
