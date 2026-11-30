-- Prove2me | solution 1 for GlobalTheory.KnownScale.known_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:21:04.274256+00:00
-- url     : https://prove2.me/submissions/a57611a8-01f4-40a1-b75b-7784d4c4543f

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfUnit
import Definitions.hex_ed.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieBaseChange
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBOn
import Definitions.hex_f7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfPolarizedPullback
import Theorems.hex_3e.hex_38.Thm_GlobalTheory_KnownScale_val_scale
import Theorems.hex_e9.hex_3d.Thm_GlobalTheory_KnownScale_det_map_cast
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_KeyPBScale_keyPB_scale
import Theorems.hex_8d.hex_67.Thm_GlobalTheory_KeyPow_constFn_mul
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_KeyPow_constFn_one
import Theorems.hex_c1.hex_38.Thm_GlobalTheory_KeyPow_exists_sec_div
import Theorems.hex_e8.hex_e8.Thm_GlobalTheory_KeyPow_smul_one_row
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.KnownScale
namespace GlobalTheory.KnownScale
theorem _root_.solution {K : Type} [Field K] {P : Out.PolAV (Sp K)} {hg rig hr th hth v hv th' hth' v' hv'} (a : Kˣ)
    (h₁ : ∀ i, LB.Sec.f th' i = constFn P.A.hom _ (a : K) * LB.Sec.f th i)
    (h : Known K ⟨P, hg, rig, hr, th, hth, v, hv⟩) : Known K ⟨P, hg, rig, hr, th', hth', v', hv'⟩ := by
  obtain ⟨t₀, ht₀⟩ := h
  have := P.isAb.comm
  choose N hN using fun i => (hv'.2 (v i) (hv.1 i)).exists
  have hdet : IsUnit (Matrix.of N).det :=
    ((GlobalTheory.LieComb.lieComb_algebra K P.A P.g v' hv'.1).2.2.2.2 (Matrix.of N) v hv' hN).1 hv
  have h₁' : ∀ i, LB.Sec.f th i = constFn P.A.hom _ ((a⁻¹ : Kˣ) : K) * LB.Sec.f th' i := fun i => by
    rw [h₁, ← _root_.mul_assoc, ← KeyPow.constFn_mul, Units.inv_mul, KeyPow.constFn_one, _root_.one_mul]
  refine ⟨((Matrix.of N).det)⁻¹ ^ 4 / (a : K) ^ 8 * t₀, fun e x hx => ?_⟩
  obtain ⟨Q, hgQ, rigQ, hrQ, s, hs, u, hu⟩ := x
  obtain ⟨eg⟩ : Nonempty (Q.g = P.g) := by
    obtain ⟨_, _, _, hg, _⟩ := hx
    exact ⟨hg⟩
  have := Q.isAb.comm
  obtain ⟨ex, -, comp, sgl, bas⟩ := GlobalTheory.LieComb.lieComb_algebra ℂ Q.A Q.g u hu.1
  let N' : Matrix (Fin Q.g) (Fin Q.g) ℂ := Matrix.of fun i j => e (Matrix.of N (i.cast eg) (j.cast eg))
  have hd : N'.det = e (Matrix.of N).det := det_map_cast e eg (Matrix.of N)
  choose u₀ hu₀ using fun i => (ex (N' i)).exists
  have hb₀ : IsLieBasis u₀ := (bas N' u₀ hu hu₀).2 (hd ▸ hdet.map e)
  choose M hM using fun i => (hb₀.2 (u i) (hu.1 i)).exists
  have hMN : Matrix.of M * N' = 1 := by
    funext i
    have k := (hu.2 (u i) (hu.1 i)).unique (comp _ (fun j => N' j) u₀ (M i) (u i) hu₀ (hM i)) (sgl i)
    rw [← Matrix.vecMul_eq_sum] at k
    refine k.trans ?_
    simpa using (smul_one_row (1 : ℂ) i).symm
  have hMd : (Matrix.of M).det = (e (Matrix.of N).det)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hd, ← Matrix.det_mul, hMN, Matrix.det_one]
  obtain ⟨s₀, e₀, e₁, hle⟩ := exists_sec_div Q.A.hom (a := e a) (b := e ((a⁻¹ : Kˣ) : K))
    (by rw [← map_mul, Units.mul_inv, map_one]) s
  have hs₀ : ∀ p : Sp ℂ, ∃ z : Q.A.left, Q.A.hom z = p ∧ z ∈ Out.nonzeroLocus s₀ :=
    fun p => (hs p).imp fun z hz => ⟨hz.1, hle hz.2⟩
  have hx₀ := KeyPBScale.keyPB_scale K ℂ e P hg rig hr th' hth' v' hv' th hth v hv _ (Matrix.of N) Q eg hgQ rigQ hrQ
    s hs u hu s₀ hs₀ u₀ hb₀ h₁' hN e₀ hu₀ hx
  have k := val_scale (hth' := hs) (hv' := hu) (N := Matrix.of M) ((map_ne_zero e).2 a.ne_zero) e₁ hM (ht₀ e _ hx₀)
  rw [hMd] at k
  rwa [map_mul, map_div₀, map_pow, map_pow, map_inv₀]
end GlobalTheory.KnownScale
