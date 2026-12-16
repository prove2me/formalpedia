-- Prove2me | Theorems.hex_14.hex_00.Thm_GlobalTheory_ThK_Bot_CoefFin_finprod_div_finprod
-- name    : GlobalTheory.ThK.Bot.CoefFin.finprod_div_finprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:48:40.376409+00:00
-- url     : https://prove2.me/theorems/14008f23-a2c7-5fc0-a78c-33d05e6294e4
-- title:
--   Coef Fin: finprod div finprod
-- statement:
--   The Coef Fin construction uses the finprod div finprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftHaarIntegralConvergent.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftHaarIntegralConvergent.lean#L23-L38

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_e4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentActionFiniteSetSchwartzInvariant
import Definitions.hex_68.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartz
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Definitions.hex_2e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepIntertwinesAction
import Definitions.hex_19.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicPureTensorEqProductLocal
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_85.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftHaarIntegralConvergent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.CoefFin
open GlobalTheory.TruncFix (truncU)

theorem GlobalTheory.ThK.Bot.CoefFin.finprod_div_finprod {ι : Type} (a b : ι → ℂ) (ha : (Function.mulSupport a).Finite) (h0 : ∏ᶠ v, a v ≠ 0)
    (T : Finset ι) (hb : ∀ v ∉ T, b v = a v) : (∏ᶠ v, b v) / ∏ᶠ v, a v = ∏ v ∈ T, b v / a v := by sorry
