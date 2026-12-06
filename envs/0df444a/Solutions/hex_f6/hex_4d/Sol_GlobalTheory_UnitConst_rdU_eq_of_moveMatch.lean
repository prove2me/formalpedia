-- Prove2me | solution 1 for GlobalTheory.UnitConst.rdU_eq_of_moveMatch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:28.908753+00:00
-- url     : https://prove2.me/submissions/98568c64-c714-4499-ad9b-df0c7d102905

import Mathlib
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LevelGroupLifts
import Definitions.hex_8e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GeneralDiagonalMatrix
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_63.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyUnfoldingCompat
import Definitions.hex_29.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchingDeterminantRootOfUnity
import Definitions.hex_ef.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTraceFormLattice
import Definitions.hex_b4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulReadingOfMovedSectionAtFrame
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyComponentIndex
import Definitions.hex_35.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReadingStatement
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegral
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_01.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecMemIdealLatHat
import Theorems.hex_80.hex_50.Thm_GlobalTheory_UnitConst_isMatch_symm
import Theorems.hex_ab.hex_2b.Thm_GlobalTheory_UnitConst_isMatch_trans
import Theorems.hex_65.hex_50.Thm_GlobalTheory_UnitConst_lact_cast_lact
import Theorems.hex_04.hex_fc.Thm_GlobalTheory_UnitConst_lact_one_cast
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_9a.hex_5f.Thm_GlobalTheory_LevelCusp_IsMatch_mem_dom
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_MoveCalc_frMove_calculus
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_33.hex_6a.Thm_GlobalTheory_exists_unique_frMove
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitConst
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GeoLevel GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable {U : Formalism.L2.PjFree.Unf Xo c σ r} {ρ : Xo.X ⟶ Xo.X} {ν : SABMap Xo.univ.t Xo.univ.t ρ}
namespace GlobalTheory.UnitConst
theorem _root_.solution (hs : ρ ≫ Xo.s = Xo.s) {k k' : U.Comp} (hE : ExactAt U k')
    {δ δ' : GL (Fin r) E} {h : IsMatch (U.X k) (U.X k') δ} {h' : IsMatch (U.X k) (U.X k') δ'}
    (m : MoveMatch U U k k' h ρ ν) (m' : MoveMatch U U k k' h' ρ ν) {w : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hD : Dom w n)
    {f : Rul Xo c} (hf : f ∈ sec Xo c w n) {x : Frame (U.X k).Ψ r} (hx : x ∈ (U.X k).dom) :
    Formalism.L2.PjFree.rdU U f k' (lact δ (castFr h.psi x)) = Formalism.L2.PjFree.rdU U f k' (lact δ' (castFr h'.psi x)) := by
  obtain ⟨ν₀, -, h₀⟩ := (GlobalTheory.MoveCalc.frMove_calculus E H Dw l Xo c).1
  have u₀ : ∀ y y' : FrPt Xo c (CAt σ), FrMove (𝟙 Xo.X) ν₀ y y' → y' = y := fun y y' hy =>
    (GlobalTheory.exists_unique_frMove E H Dw l Xo c _ ν₀ (Category.id_comp _) _ y).2 _ _ ν₀ rfl hy (h₀ _ y)
  have h'' := isMatch_trans (isMatch_symm h) h'
  have mm : MoveMatch U U k' k' h'' (𝟙 Xo.X) ν₀ := by
    intro z y' hy'
    rw [u₀ _ _ hy']
    have hz := (isMatch_symm h).mem_dom z.2
    obtain ⟨y, hy⟩ := (GlobalTheory.exists_unique_frMove E H Dw l Xo c ρ ν hs _ (U.un k ⟨_, hz⟩)).1
    obtain ⟨a1, a2⟩ := m _ y hy
    obtain ⟨b1, b2⟩ := m' _ y hy
    have e1 : (⟨_, h.mem_dom hz⟩ : (U.X k').dom) = z := Subtype.ext (by
      show lact δ (castFr h.psi (lact δ⁻¹ (castFr (isMatch_symm h).psi z.1))) = z.1
      rw [lact_cast_lact, mul_inv_cancel, lact_one_cast])
    have e2 : (⟨_, h'.mem_dom hz⟩ : (U.X k').dom) = ⟨_, h''.mem_dom z.2⟩ := Subtype.ext (lact_cast_lact _ _ _ _ _)
    rw [e1] at a1 a2
    rw [e2] at b1 b2
    exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩
  rw [hE _ h'' _ ν₀ (Category.id_comp _) mm w n hD f hf f hf (fun y y' hy => by rw [u₀ y y' hy]) _ (h.mem_dom hx),
    lact_cast_lact, inv_mul_cancel_right]
end GlobalTheory.UnitConst
