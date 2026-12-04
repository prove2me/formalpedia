-- Prove2me | solution 1 for PositivityTheory.ThKCT.IwaG.exists_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:56:48.433479+00:00
-- url     : https://prove2.me/submissions/19553630-7737-470a-aca0-f9f16e755400

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_5e.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_IwaGlob
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ca.hex_31.Thm_PositivityTheory_ThKCT_Fr_cartan_det
import Theorems.hex_24.hex_5d.Thm_PositivityTheory_ThKG_Tow_Levi_ad_ext
import Theorems.hex_6a.hex_b8.Thm_PositivityTheory_ThKG_Tow_Levi_exists_inf
import Theorems.hex_2c.hex_b6.Thm_PositivityTheory_ThKG_Tow_Levi_exists_lift
import Theorems.hex_a8.hex_d6.Thm_PositivityTheory_ThKG_Tow_Levi_exists_move
import Theorems.hex_c7.hex_35.Thm_PositivityTheory_ThKG_Tow_Levi_hf_apply
import Theorems.hex_d5.hex_9e.Thm_PositivityTheory_ThKG_Tow_Levi_hf_mulVec
import Theorems.hex_8a.hex_ee.Thm_PositivityTheory_ThKG_Tow_Levi_iso_map_piInf
import Theorems.hex_81.hex_7e.Thm_PositivityTheory_ThKG_Tow_Levi_iso_of_hf
import Theorems.hex_25.hex_26.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_cA
import Theorems.hex_ab.hex_1d.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_incl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open PositivityTheory.ThKG.Tow.Levi (hf hf_apply hf_mulVec iso_of_hf exists_move piInf_incl piInf_cA iso_map_piInf exists_lift exists_inf ad_ext)
open PositivityTheory.ThK (latW KAt)
open PositivityTheory.ThKCT.IwaG
namespace PositivityTheory.ThKCT.IwaG
theorem _root_.solution {n : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} (hM : ∀ i j, star (M j i) = M i j) (hθ : IsCartan M θ)
    {v : Fin n → ℂ} (hv0 : v ≠ 0) (hvv : hf M v v = 0) {g g' : Matrix (Fin n) (Fin n) ℂ} (h1 : g * g' = 1)
    (h2 : gᵀ * M * g.map star = M) :
    ∃ (p p' : Matrix (Fin n) (Fin n) ℂ) (t : ℂ), t ≠ 0 ∧ p * p' = 1 ∧ pᵀ * M * p.map star = M ∧ p *ᵥ v = t • v ∧
      Commute (p' * g) θ := by
  have hd := cartan_det hθ
  obtain ⟨c1, c2, c3⟩ := hθ
  have hgv : g *ᵥ (g' *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  obtain ⟨κ, t, ht, k1, k2, k3⟩ := exists_move hM c1 c2 c3 hv0 (v' := g' *ᵥ v)
    (fun h => hv0 (by rw [← hgv, h, Matrix.mulVec_zero])) hvv (by rw [← h2, ← hf_mulVec, hgv, hvv])
  have hκ : IsUnit κ.det := by
    have e := congrArg Matrix.det k1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at e
    refine IsUnit.mk0 _ fun h => hd ?_
    rw [h, zero_mul, zero_mul] at e
    exact e.symm
  have h1' := mul_eq_one_comm.1 h1
  refine ⟨g * κ, κ⁻¹ * g', t, ht, ?_, iso_of_hf fun x y => ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc κ, Matrix.mul_nonsing_inv _ hκ, one_mul, h1]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf_mulVec, h2, hf_mulVec, k1]
  · rw [← Matrix.mulVec_mulVec, k3, Matrix.mulVec_smul, hgv]
  · rw [mul_assoc, h1', mul_one]
    obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det κ).2 hκ
    rw [← Matrix.coe_units_inv]
    exact k2.units_inv_left
end PositivityTheory.ThKCT.IwaG
