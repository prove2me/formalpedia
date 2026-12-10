-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E2.ker_eq_of_isOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:48:27.47887+00:00
-- url     : https://prove2.me/submissions/12b569dd-2f26-41e0-9741-24e8b43c3404

import Definitions.hex_d9.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OrthogonalKeepingHolds
import Definitions.hex_ad.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_ConvEqOfIsROp
import Theorems.hex_05.hex_38.Thm_PositivityTheory_Rg_BcB_E2_ker_approx
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_CompanionTheory_Bump_bumpEx
import Theorems.hex_1e.hex_4e.Thm_GlobalTheory_CompanionTheory_KernelColumns_colOp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_32.hex_ee.Thm_PositivityTheory_Rg_BcB_E1_bumpEx
import Theorems.hex_81.hex_f8.Thm_PositivityTheory_Rg_BcB_E1_colOp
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
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2
namespace PositivityTheory.Rg.BcB.E2
theorem _root_.solution (X : Ctx) {ι : Type} [Fintype ι] {Φ Φ' : Matrix ι ι (X.G → ℂ)} {T : X.Hs ι →L[ℂ] X.Hs ι}
    (h : ∀ i j, Tst (Φ i j)) (h' : ∀ i j, Tst (Φ' i j)) (hT : X.IsOp Φ T) (hT' : X.IsOp Φ' T) (i j : ι) (x y : X.G) :
    ker X.Γ (Φ i j) x y = ker X.Γ (Φ' i j) x y := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨W, hW, a⟩ := ker_approx X _ (h i j) x y _ (half_pos hε)
  obtain ⟨W', hW', a'⟩ := ker_approx X _ (h' i j) x y _ (half_pos hε)
  obtain ⟨ψ, hψ, hs⟩ := bumpEx X _ (Filter.inter_mem hW hW')
  obtain ⟨c1, c2⟩ := colOp X ι ψ hψ.1
  obtain ⟨u, hu⟩ := c1 y j
  obtain ⟨v, hv⟩ := c1 x i
  have e := ((c2 Φ T h hT y j u hu).2 x i v hv).symm.trans ((c2 Φ' T h' hT' y j u hu).2 x i v hv)
  have b := a ψ hψ (hs.trans Set.inter_subset_left)
  have b' := a' ψ hψ (hs.trans Set.inter_subset_right)
  rw [e, ← dist_eq_norm] at b
  rw [← dist_eq_norm] at b'
  linarith [dist_triangle_left (ker X.Γ (Φ i j) x y) (ker X.Γ (Φ' i j) x y) (ker X.Γ (cv X.μ (adj ψ) (cv X.μ (Φ' i j) ψ)) x y)]
end PositivityTheory.Rg.BcB.E2
