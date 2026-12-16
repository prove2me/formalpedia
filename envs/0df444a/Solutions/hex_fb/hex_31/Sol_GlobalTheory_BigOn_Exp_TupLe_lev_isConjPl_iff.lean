-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.TupLe.lev_isConjPl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:27:16.339048+00:00
-- url     : https://prove2.me/submissions/4a5c1686-0d56-41b4-89b6-9ea0dbc8bf94

import Mathlib
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Definitions.hex_ca.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRows
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelDatumReferenceTupleSmallField
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_e2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionGlobal
import Theorems.hex_db.hex_5e.Thm_GlobalTheory_BigOn_Exp_TupLe_isConjPl_div
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ea.hex_e9.Thm_Formalism_L2_DIV_IsConjPl_eq_conjPl
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6d.hex_2f.Thm_GlobalTheory_BigOn_Exp_isConjPl_of_lev
import Theorems.hex_c1.hex_e0.Thm_GlobalTheory_ChoiceAdm_isConjPl_of_lev
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_GoodPrimes_isConjPl_iff
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_MemN_HalfPlaces_isConjPl_iff
import Theorems.hex_13.hex_6e.Thm_GlobalTheory_TwistDet_isConjPl_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TupLe
variable {D : D7}
namespace GlobalTheory.BigOn.Exp.TupLe
theorem _root_.solution {P P' : Pl D.host.E} : Lev.IsConjPl P P' ↔ P' = Formalism.L2.DIV.conjPl P := by
  refine ⟨fun h => (isConjPl_div (isConjPl_of_lev h)).eq_conjPl, ?_⟩
  rintro rfl
  have h : Lev.IsConjPl P (Formalism.DivisionValues.conjPl P) := GlobalTheory.GoodPrimes.isConjPl_iff.2 rfl
  rwa [(isConjPl_div (isConjPl_of_lev h)).eq_conjPl] at h
end GlobalTheory.BigOn.Exp.TupLe
