-- Prove2me | solution 1 for GlobalTheory.MixHtCalc.arFormExists_arMix_heightProjection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T16:44:31.595787+00:00
-- url     : https://prove2.me/submissions/ef1d34c1-2cf4-415f-9a6a-dcdf26982acf

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_3e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedHeightOfArchimedeanIntegralsStatement
import Definitions.hex_d2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionNumberExistsOfMixedHeightsStatement
import Definitions.hex_bf.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithHeightEqMixedHeightDiagonalStatement
import Definitions.hex_4e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithMixedInterInductiveOfMixedHeightsStatement
import Definitions.hex_07.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHeightProjectionFormulaEveryPointStatement
import Definitions.hex_ea.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatements
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_2e.hex_84.Thm_GlobalTheory_MixHt_isAmb_of_isArithVar
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_83.hex_3c.Thm_GlobalTheory_T_arithHeight_projectionFormula_every_point
import Theorems.hex_2e.hex_51.Thm_GlobalTheory_T_arithIntersectionNumber_exists_of_mixedHeights
import Theorems.hex_d8.hex_ac.Thm_GlobalTheory_T_arithMixedInterInductive_of_mixedHeights
import Theorems.hex_86.hex_73.Thm_GlobalTheory_T_exists_arithHeight_eq_mixedHeight_diagonal
import Theorems.hex_7c.hex_1a.Thm_GlobalTheory_T_exists_mixedHeight_of_archimedean_integrals
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open GlobalTheory GlobalTheory.MixHtCalc
namespace GlobalTheory.MixHtCalc
theorem _root_.solution (hI : ArchInteg) (hR : ArchRecip) :
    GlobalTheory.Published.ArFormExists ∧ GlobalTheory.Published.ArMix ∧ GlobalTheory.Published.HeightProjection := by
  have hE := GlobalTheory.T.exists_mixedHeight_of_archimedean_integrals hI hR
  refine ⟨GlobalTheory.T.arithIntersectionNumber_exists_of_mixedHeights hI hE, GlobalTheory.T.arithMixedInterInductive_of_mixedHeights hI hE, ?_⟩
  intro k _ X Y _ p q D e hX hY π hπ _ _ L h hh
  obtain ⟨T, hT⟩ := hE k Y q (isAmb_of_isArithVar hY) (e + 1)
  obtain ⟨h', hh', -⟩ := GlobalTheory.T.exists_arithHeight_eq_mixedHeight_diagonal hI k Y q e hY T hT (L.pull π hπ)
  exact ⟨h', hh', GlobalTheory.T.arithHeight_projectionFormula_every_point k X Y p q D e hX hY π hπ L h h' hh hh' (genericPoint Y)⟩
end GlobalTheory.MixHtCalc
