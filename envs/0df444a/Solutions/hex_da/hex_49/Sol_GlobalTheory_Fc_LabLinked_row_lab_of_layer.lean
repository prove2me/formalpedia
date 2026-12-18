-- Prove2me | solution 1 for GlobalTheory.Fc.LabLinked.row_lab_of_layer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T10:00:16.997878+00:00
-- url     : https://prove2.me/submissions/88e81f9c-93fb-487b-9b7a-f134776502c1

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RootsOfUnityRingLeWittIntegers
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_a8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowTruthOfLabelTieStatement
import Definitions.hex_55.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConstructedSpectralObjectsIrreducibilityConditioStatement
import Definitions.hex_d9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsTerAlt
import Definitions.hex_df.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodFtEntries
import Theorems.hex_b2.hex_66.Thm_GlobalTheory_Fc_LabLinked_row_lab_of_good
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_Fc_RowL_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.HeightCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG GlobalTheory.LabPin.instCM
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.LabLinked
namespace GlobalTheory.Fc.LabLinked
theorem _root_.solution : GlobalTheory.GLq.Green → GlobalTheory.Published.ZelevinskyPolynomialRing → GlobalTheory.Published.DepthZeroInertia → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP), (∀ K B f T w Z Wt p0 t nch n xd c, N K B f T w Z Wt p0 t nch n xd c → Nonempty (GlobalTheory.HeightCounting.Up.NEb hL K B f T w Z Wt p0 t nch n xd c)) → RL.At (prmR N S Γ) (fun Q L => Row Q L (AtAll fun D _ _ (_ : Bundle _ _ _) => Formalism.BasicNotions.GoodFTAll D)) → RL.At (prmR N S Γ) RL.LabelCondition :=
  fun hG hZ hDZ hL N S Γ hN =>
    row_lab_of_good hG hZ hDZ hL N S Γ fun K B f T w Z Wt p0 t nch n xd c m =>
      (hN K B f T w Z Wt p0 t nch n xd c m).elim fun e => e.1.zeta
end GlobalTheory.Fc.LabLinked
