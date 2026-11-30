-- Prove2me | solution 1 for GlobalTheory.ArcCM.SplitLat.exists_cmLat_abelianPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:07:27.67855+00:00
-- url     : https://prove2.me/submissions/dd240df5-b9aa-459c-ad9e-1b8834844395

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_28.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TraceMulConjIntIffMemOfMulDifferentEqOne
import Definitions.hex_67.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FinrankInt
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChange
import Definitions.hex_b1.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicIndexSums
import Definitions.hex_6d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmLatticeDataAbelianPartSplitPoint
import Theorems.hex_20.hex_ae.Thm_GlobalTheory_ArcCM_SplitLat_herm_smul_left
import Theorems.hex_cd.hex_84.Thm_GlobalTheory_ArcCM_SplitLat_perFr_flow
import Theorems.hex_1f.hex_42.Thm_GlobalTheory_ArcCM_SplitLat_eq_zero_of_trace
import Theorems.hex_fb.hex_80.Thm_GlobalTheory_ArcCM_SplitLat_eq_zero_of_rank_one
import Theorems.hex_df.hex_09.Thm_GlobalTheory_ArcCM_SplitLat_apply_eq_zero
import Theorems.hex_e0.hex_e2.Thm_GlobalTheory_ArcCM_SplitLat_exists_cmLat
import Theorems.hex_52.hex_78.Thm_GlobalTheory_AnArc_EF_apply
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d8.hex_66.Thm_GlobalTheory_CM_LatModel_exists_cmLat
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ea.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_eq_zero_of_trace
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_9c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_FD_IsotropicIndexSums_isotropicIndex_bounds
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.SplitLat
open GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ArcCM.SplitLat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (Uw : UnfWit U) (k : U.Comp) (ξ' : Fin r → E) (x : Frame (U.X k).Ψ r) (Xx : DataX E r) (hX : Xx.toData = U.X k) (𝔄 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (La : ℝ) (lam : Fin (r - 2) → Fin r → E), GoodEmb c σ → IsUnf U → (U.X k).IsIso ξ' → x ∈ (U.X k).dom → 𝔄 ≠ 0 → Xx.Λ = Submodule.span (𝓞 E) {v | ∃ a ∈ 𝔄, ∃ u ∈ Xx.L', v = a • u} → SplitData Xx ξ' La (hX ▸ x) lam → letI := H.starRing; ∀ (A : AnArc (𝓞 E)) (gam : (Uw.F.Di (Uw.ik k)).La ≃ₗ[𝓞 E] A.La) (ξ : Module.Dual ℤ A.X) (DB : Datum H) (tyB : Fin A.gB → (E →+* ℂ)) (eB : DB.La ≃+ A.abelian₂), OnOrbit Uw k ξ' x A gam ξ → Module.finrank (𝓞 E) A.X = 1 → DB.p = Dw.p - 1 → DB.q = Dw.q - 1 → ∀ hB : AbDat H A DB tyB eB, ∃ Z : GlobalTheory.CM.CMLat hB.2.2.2.2 DB.p DB.q, ∀ j (τ : E →+* ℂ), ‖τ (Z.hh j : E)‖ ≤ La ^ 2 := by
  intro E _ _ _ H Dw l Xo c _ _ σ r U Uw k ξ' x Xx hX 𝔄 La lam _ hU hξ hx h𝔄 hΛ hl
  letI := H.starRing
  intro A gam ξ DB tyB eB hO hrk hp hq hB
  obtain ⟨hr, h2, -⟩ := hU
  obtain ⟨hp0, hΨ⟩ := h2 k
  obtain ⟨hEF, ⟨t, ht, htξ⟩, T₀, hT⟩ := hO
  obtain ⟨s, hs, h, hh⟩ := hT (((T₀ + 1 : ℝ) : ℂ) * Complex.I) (by simp)
  obtain ⟨τ₀⟩ : Nonempty (U.X k).Ψ := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    by_cases hτ : τ ∈ (U.X k).Ψ
    · exact ⟨⟨τ, hτ⟩⟩
    · exact ⟨⟨ComplexEmbedding.conjugate τ, by
        by_contra h'
        exact hτ (((U.X k).cmType τ).2 h')⟩⟩
  obtain ⟨hb1, hb2⟩ := IsotropicIndexSums.isotropicIndex_bounds (U.X k) hξ.2.1 hξ.2.2 τ₀
  have hξy : ∀ v, ((ξ (gam v).y : ℤ) : ℚ) =
      Algebra.trace ℚ E (-(U.X k).ξ0 * herm (U.X k).Gm (Uw.φ k v : Fin r → E) ξ') := fun v => by
    rw [← htξ, LinearMap.IsAlt.neg (Uw.F.Di (Uw.ik k)).alt, Uw.iso, ht]
  have hξb : ∀ (b : 𝓞 E) v, ((ξ (b • (gam v).y) : ℤ) : ℚ) =
      Algebra.trace ℚ E ((b : E) * (-(U.X k).ξ0 * herm (U.X k).Gm (Uw.φ k v : Fin r → E) ξ')) := fun b v => by
    rw [← AnArc.La.smul_y, ← map_smul, hξy, map_smul, Submodule.coe_smul, ← algebraMap_smul E, herm_smul_left,
      mul_left_comm]
  have hξ0 : ξ ≠ 0 := fun h0 => by
    have : (Uw.F.Di (Uw.ik k)).EF t = (Uw.F.Di (Uw.ik k)).EF 0 := LinearMap.ext fun v => by
      simpa [h0] using htξ v
    apply hξ.2.2
    rw [← ht, (Uw.F.Di (Uw.ik k)).unimod.1 this]
    simp
  have hy : ∀ v, herm (U.X k).Gm (Uw.φ k v : Fin r → E) ξ' = 0 → (gam v).y = 0 := fun v hv =>
    eq_zero_of_rank_one hrk ξ hξ0 fun b => by
      have := hξb b v
      rw [hv] at this
      simpa using this
  have hty : (gam t).y = 0 := hy t (ht ▸ ht ▸ hξ.2.1)
  have htl : (gam t).l = 0 := by
    refine A.Ef_bij.1 (LinearMap.ext fun m => ?_)
    have h1 := htξ (gam.symm (AnArc.La.mk 0 0 m))
    rw [← hEF, gam.apply_symm_apply, AnArc.EF_apply] at h1
    simpa using h1
  let L₀ : A.La →ₗ[𝓞 E] DB.La :=
    { toFun := fun v => eB.symm v.l
      map_add' := fun _ _ => by simp
      map_smul' := fun a v => eB.injective (by simp [hB.2.2.1]) }
  let L : (U.X k).Λ →ₗ[𝓞 E] DB.La := L₀ ∘ₗ gam.toLinearMap ∘ₗ (Uw.φ k).symm.toLinearMap
  have hL : ∀ v, eB (L (Uw.φ k v)) = (gam v).l := fun v => by simp [L, L₀]
  refine exists_cmLat H (U.X k) x hx Xx hX 𝔄 h𝔄 hb1 (by omega) (by omega) hΨ hΛ DB hB.2.2.2.2 L ξ' hξ ?_ ?_ ?_ ?_
    La lam hl
  · have : (⟨ξ', hξ.1⟩ : (U.X k).Λ) = Uw.φ k t := Subtype.ext ht.symm
    apply eB.injective
    rw [this, hL, htl, map_zero]
  · intro a b ha hb
    obtain ⟨a, rfl⟩ := (Uw.φ k).surjective a
    obtain ⟨b, rfl⟩ := (Uw.φ k).surjective b
    rw [← Uw.iso, ← hEF, hB.2.2.2.1, hL, hL, AnArc.EF_apply, hy a ha, hy b hb]
    simp
  · intro z
    refine ⟨Uw.φ k (gam.symm (AnArc.La.mk 0 0 (eB z))), ?_, eB.injective (by rw [hL]; simp)⟩
    have := eq_zero_of_trace fun b => (hξb b (gam.symm (AnArc.La.mk 0 0 (eB z)))).symm.trans (by simp)
    exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 (U.X k).ξ0_ne)
  · rintro a ha i ⟨c', hc'⟩
    obtain ⟨a, rfl⟩ := (Uw.φ k).surjective a
    let π : (Fin Uw.g → ℂ) →ₗ[ℂ] (Fin A.gB → ℂ) := LinearMap.snd ℂ _ _ ∘ₗ h.toLinearMap
    have hπ : ∀ v, π (Uw.Pm k ⟨_, hs⟩ v) = A.ct (gam v).y + (gam v).l := fun v => by
      simp [π, hh]
    have hper := Uw.period k ⟨_, hs⟩
    have key := apply_eq_zero _ tyB π (Uw.Pm k ⟨_, hs⟩) hper.2.2.2.1 (fun b m j => by
      rw [← funext (hper.1 b m), hπ, hπ, map_smul, AnArc.La.smul_y, AnArc.La.smul_l, A.ct_smul, AnArc.coe_FLam,
        ← map_add, hB.1]) i (Uw.Pm k ⟨_, hs⟩ a) (Uw.Pm k ⟨_, hs⟩ t) (by simp [hπ, hty, htl]) c' (fun j hj => by
      rw [Uw.Pm_eq, Uw.Pm_eq, ht, perFr_flow _ hξ.2.1 hb1 _ _ ha, perFr_flow _ hξ.2.1 hb1 _ _ hξ.2.1, hj, hc'])
    rw [hπ, hy a ha, map_zero, zero_add, ← hL] at key
    exact key
end GlobalTheory.ArcCM.SplitLat
