-- Prove2me | solution 1 for GlobalTheory.CompPhase.sndT_exA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:18:00.141479+00:00
-- url     : https://prove2.me/submissions/0aa73e72-91b7-4a32-b726-2f18a1e09a2f

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatiblePhaseExists
import Theorems.hex_11.hex_cc.Thm_GlobalTheory_CompPhase_map_ex_skw
import Theorems.hex_58.hex_58.Thm_GlobalTheory_CompPhase_sndT_adj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_mul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompPhase
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.CompPhase
theorem _root_.solution (e : Matrix (Fin V.rank) (Fin V.rank) D.host.E)
    {y a : Matrix (Fin V.rank) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E)}
    (hb : (sndT D.host.F D.host.E).mapMatrix (y - a) = 0) :
    (sndT D.host.F D.host.E).mapMatrix (exA V e y) = (sndT D.host.F D.host.E).mapMatrix (exA V e a) := by
  have h2 := sndT_adj hb
  have hm := GlobalTheory.AutFunCompare.adj_mul D.sp.cm V
  unfold exA
  generalize GlobalTheory.AutFunCompare.adj D.sp.cm V = st at h2 hm ⊢
  generalize (sndT D.host.F D.host.E).mapMatrix (m := Fin V.rank) = π at hb h2 ⊢
  exact map_ex_skw π hb h2 hm
end GlobalTheory.CompPhase
