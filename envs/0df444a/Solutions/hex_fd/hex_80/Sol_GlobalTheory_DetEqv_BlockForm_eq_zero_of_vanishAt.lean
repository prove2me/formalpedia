-- Prove2me | solution 1 for GlobalTheory.DetEqv.BlockForm.eq_zero_of_vanishAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:39:27.190789+00:00
-- url     : https://prove2.me/submissions/15302bfe-e9fb-41e8-8e88-065fac7b7f27

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
import Theorems.hex_39.hex_16.Thm_GlobalTheory_DetEqv_BlockForm_mul_leviEmb_castAdd
import Theorems.hex_11.hex_09.Thm_GlobalTheory_DetEqv_BlockForm_mul_leviEmb_natAdd
import Theorems.hex_b5.hex_90.Thm_GlobalTheory_DetEqv_BlockForm_pullSB_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm
variable {k : Type} [Field k] [TopologicalSpace k]
namespace GlobalTheory.DetEqv.BlockForm
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (x m n : ℕ), GlobalTheory.DetEqv.VanishAt k n → n < m → ∀ μ : kˣ →* ℂˣ, (∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) →
    ∀ L : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin (x + m)) k) →ₗ[ℂ] ℂ,
      (∀ (g : GL (Fin (![x, m] 1)) k) (Φ Φ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin (x + m)) k)),
        (∀ X : Matrix (Fin n) (Fin (x + m)) k, (Φ' : Matrix (Fin n) (Fin (x + m)) k → ℂ) X =
          (Φ : Matrix (Fin n) (Fin (x + m)) k → ℂ) (X * ((GlobalTheory.SmGL.leviEmb k (GlobalTheory.ThK.MidJac.e2 x m)
            (Pi.mulSingle (1 : Fin 2) g) : GL (Fin (x + m)) k) : Matrix (Fin (x + m)) (Fin (x + m)) k))) →
        L Φ' = (μ (Matrix.GeneralLinearGroup.det g) : ℂ) * L Φ) →
      L = 0 := by
  intro k _ _ _ _ x m n hV hnm μ hμ L hL
  have key : L ∘ₗ pullSB (splitCols (k := k) n x m) = 0 := by
    refine hV (Matrix (Fin n) (Fin x) k) m hnm μ hμ _ fun g Φ Φ' h => ?_
    refine hL (show GL (Fin (![x, m] 1)) k from g) _ _ fun X => ?_
    rw [pullSB_apply, pullSB_apply]
    refine (h _ _).trans (congrArg _ (Prod.ext ?_ ?_))
    · funext i j
      exact (mul_leviEmb_castAdd n x m X _ i j).symm
    · funext i j
      exact (mul_leviEmb_natAdd n x m X g i j).symm
  ext Φ
  have hΦ : Φ = pullSB (splitCols (k := k) n x m) (pullSB (splitCols (k := k) n x m).symm Φ) := by
    ext X
    rw [pullSB_apply, pullSB_apply, Homeomorph.symm_apply_apply]
  rw [hΦ]
  exact LinearMap.congr_fun key _
end GlobalTheory.DetEqv.BlockForm
