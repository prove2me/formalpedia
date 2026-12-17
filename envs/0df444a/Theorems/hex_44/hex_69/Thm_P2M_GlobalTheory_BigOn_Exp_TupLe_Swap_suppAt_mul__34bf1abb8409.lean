-- Prove2me | Theorems.hex_44.hex_69.Thm_P2M_GlobalTheory_BigOn_Exp_TupLe_Swap_suppAt_mul__34bf1abb8409
-- name    : P2M_GlobalTheory_BigOn_Exp_TupLe_Swap_suppAt_mul__34bf1abb8409
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:35.88913+00:00
-- url     : https://prove2.me/theorems/446999e6-7411-52d4-b0e1-ea0511b41c5a
-- title:
--   P2 M Global Theory Big On Exp Tup Le Swap supp At mul  34bf1abb8409: P2 M Global Theory Big On Exp Tup Le Swap supp At mul  34bf1abb8409
-- statement:
--   The P2 M Global Theory Big On Exp Tup Le Swap supp At mul  34bf1abb8409 construction uses the P2 M Global Theory Big On Exp Tup Le Swap supp At mul  34bf1abb8409 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuppAtMul.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuppAtMul.lean#L50-L58

import Mathlib
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_85.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VStdOfOrthonormalSpan
import Definitions.hex_2c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuppAtMul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open GlobalTheory.ConjTwist (BaseOf UnitOff)
open GlobalTheory.FlatVecSum (princ)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TupLe GlobalTheory.BigOn.Exp.TupLe.Swap

theorem P2M_GlobalTheory_BigOn_Exp_TupLe_Swap_suppAt_mul__34bf1abb8409 {D : D7} {V : HSp D} {e : AE D} {a b : GA D V} (ha : SuppAt e V a) (hb : SuppAt e V b) :
    SuppAt e V (a * b) := by sorry

alias «GlobalTheory».«BigOn».«Exp».«TupLe».«Swap».«suppAt_mul'» := P2M_GlobalTheory_BigOn_Exp_TupLe_Swap_suppAt_mul__34bf1abb8409
