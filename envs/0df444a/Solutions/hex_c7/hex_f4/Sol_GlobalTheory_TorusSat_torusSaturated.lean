-- Prove2me | solution 1 for GlobalTheory.TorusSat.torusSaturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T21:49:27.319065+00:00
-- url     : https://prove2.me/submissions/9e1c28ba-55b2-4c39-974f-afff2d1367ff

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_f4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLieAlgebraCoordinateLinearEquivStatement
import Definitions.hex_1b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusClosedImmersionGenericFromSpecialStatement
import Definitions.hex_ee.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLieAlgebraRetractionExistsStatement
import Definitions.hex_8c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSaturatedStatement
import Theorems.hex_d1.hex_fb.Thm_GlobalTheory_TorusSat_lieCongr_of_retraction
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_75.hex_48.Thm_GlobalTheory_ArcTransport_GtRel_torus
import Theorems.hex_d4.hex_5a.Thm_GlobalTheory_ArcTransport_IsTransport_torus
import Theorems.hex_48.hex_c7.Thm_GlobalTheory_MatchRigid_IsTransport_torus
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_Published_SemiAbelianHomExtension_dvr
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_83.hex_ec.Thm_GlobalTheory_T_torus_closed_immersion_special_of_generic
import Theorems.hex_1b.hex_af.Thm_GlobalTheory_T_torus_lie_algebra_coordinate_linear_equiv
import Theorems.hex_fb.hex_5a.Thm_GlobalTheory_T_torus_lie_algebra_retraction_exists
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bf.hex_27.Thm_GlobalTheory_ZJ_Core_Test_isSemiAbelian
import Theorems.hex_ef.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_dvr
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory GlobalTheory.TorusSat
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraMaps (torus lieMap lieAdd LieCongr IsLieLinear lieCoord IsSaturatedTorus TorusSaturated)
namespace GlobalTheory.TorusSat
theorem _root_.solution (h : GlobalTheory.CovTop.Hypotheses2) : TorusSaturated := by
  intro R _ _ _ K _ _ _ G _ hG r uK huK hci
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ :=
    GlobalTheory.Published.SemiAbelianHomExtension.dvr (K := K) h.p22 (G := torus R r) (H := G)
      (GlobalTheory.Diag.isSemiAbelian _ _) hG uK
  refine ⟨u, hu, hu', fun u' h1 h2 => huniq u' ⟨h1, h2⟩, ?_⟩
  have hsp := GlobalTheory.T.torus_closed_immersion_special_of_generic h R K G hG r u hu (hu' ▸ hci)
  obtain ⟨ρ, hρ, hρu⟩ := GlobalTheory.T.torus_lie_algebra_retraction_exists R G hG.smooth r u hsp
  exact ⟨hsp, fun x y hxy => lieCongr_of_retraction u ρ hρ hρu _ x y hxy, GlobalTheory.T.torus_lie_algebra_coordinate_linear_equiv R r, ρ, hρ, hρu⟩
end GlobalTheory.TorusSat
