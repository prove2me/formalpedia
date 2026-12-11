-- Prove2me | Theorems.hex_28.hex_1d.Thm_GlobalTheory_CovTop_GoodWCore_goodW_core
-- name    : GlobalTheory.CovTop.GoodWCore.goodW_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:29:53.516012+00:00
-- url     : https://prove2.me/theorems/281d3c79-43ac-5135-946f-7829b4739ceb
-- title:
--   Good WCore: good W core
-- statement:
--   The Good WCore construction uses the good W core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowGoodWeightDictionary.lean#L24-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowGoodWeightDictionary.lean#L24-L82

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicLinearIndependent
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCuspFormsFullLattice
import Definitions.hex_1b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CnormMapConjMulVec
import Definitions.hex_0b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowGoodWeightDictionary
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_be.hex_3f.Thm_Formalism_L2_PjFree_isVal_valSet
import Theorems.hex_e5.hex_a9.Thm_Formalism_L2_Pj_isVal_valSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.GoodWCore
set_option maxHeartbeats 8000000

theorem GlobalTheory.CovTop.GoodWCore.goodW_core {D : D7} (T : CoreJ D) (hT : LawsJ T) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j)
    (hl : FullLat (T.cuspA j (wtA w) w.n) (valSet (T.Q.Xo j) T.Q.c (algCls (T.Q.Xo j) T.Q.c))
      fun la => isVal_valSet la) :
    GoodW (T.U j) (xiR D) (T.V j) (T.dict j) (wtZ (wtA w) w.n) := by sorry
