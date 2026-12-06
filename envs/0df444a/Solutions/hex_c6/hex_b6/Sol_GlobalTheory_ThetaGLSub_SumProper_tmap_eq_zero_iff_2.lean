-- Prove2me | solution 2 for GlobalTheory.ThetaGLSub.SumProper.tmap_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:16.719862+00:00
-- url     : https://prove2.me/submissions/c41693aa-db7e-4138-8f8f-a8c83ad8455b

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
import Theorems.hex_e2.hex_8a.Thm_GlobalTheory_ThetaGLSub_SumProper_tmap_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLSub.SumProper
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
variable {χ : GL (Fin n) k →* ℂˣ}
namespace GlobalTheory.ThetaGLSub.SumProper
theorem _root_.solution (M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ)) {V : Type} [AddCommGroup V]
    [Module ℂ V] (e : (SB (Matrix (Fin n) (Fin m) k) ⧸ res M) →ₗ[ℂ] V) (he : Function.Injective e)
    (Φ : SB (Matrix (Fin n) (Fin m) k)) : tmap M e Φ = 0 ↔ (Φ : Matrix (Fin n) (Fin m) k → ℂ) ∈ M := by
  rw [tmap_apply]
  constructor
  · intro h
    have h1 := congrArg (TensorProduct.rid ℂ V) h
    rw [TensorProduct.rid_tmul, one_smul, map_zero] at h1
    have h2 : (res M).mkQ Φ = 0 := he (h1.trans (map_zero e).symm)
    exact (Submodule.Quotient.mk_eq_zero (res M)).1 h2
  · intro h
    have h2 : (res M).mkQ Φ = 0 := (Submodule.Quotient.mk_eq_zero (res M)).2 h
    rw [h2, map_zero, TensorProduct.zero_tmul]
end GlobalTheory.ThetaGLSub.SumProper
