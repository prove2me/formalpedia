-- Prove2me | solution 1 for Formalism.IndefR.Obj.pageTies_rfl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:17.852854+00:00
-- url     : https://prove2.me/submissions/a8ed7c4e-59fd-483f-bd4c-597f8b523e0b

import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_ea.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_MirabolicInclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Obj
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.IndefR.Links Formalism.IndefR.Arith
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A) (c : OnConst) (I : OnIn R)
namespace Formalism.IndefR.Obj
theorem _root_.solution : OnPage.SecondRatioDefinition (onObjOf R F c I) ∧
    OnPage.TieBp (onObjOf R F c I) ∧ OnPage.TieNc (onObjOf R F c I) := ⟨rfl, rfl, rfl⟩
end Formalism.IndefR.Obj
