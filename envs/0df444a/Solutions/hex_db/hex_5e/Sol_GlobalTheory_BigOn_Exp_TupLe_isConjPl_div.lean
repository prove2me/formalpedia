-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.TupLe.isConjPl_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:28:14.073198+00:00
-- url     : https://prove2.me/submissions/9a583502-0322-419c-b2e1-1c2135e4f8ab

import Mathlib
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Definitions.hex_ca.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRows
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelDatumReferenceTupleSmallField
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_e2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawLeftRestrictionGlobal
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_41.hex_4c.Thm_GlobalTheory_ChoiceAdm_star_eq_conj
import Theorems.hex_d8.hex_88.Thm_GlobalTheory_NormSum_AdLattice_star_eq_conj
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_f2.hex_2e.Thm_GlobalTheory_TypePlaces_star_eq_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
theorem _root_.solution {P P' : Pl D.host.E} (h : Formalism.BasicNotions.IsConjPl D.host P P') : Formalism.L2.DIV.IsConjPl P P' :=
  fun a b e => h a b (by rw [e, Formalism.BasicNotions.Examples₂.star_eq_conj])
end GlobalTheory.BigOn.Exp.TupLe
