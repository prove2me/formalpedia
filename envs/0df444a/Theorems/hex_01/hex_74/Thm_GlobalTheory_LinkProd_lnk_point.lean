-- Prove2me | Theorems.hex_01.hex_74.Thm_GlobalTheory_LinkProd_lnk_point
-- name    : GlobalTheory.LinkProd.lnk_point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:05:07.093047+00:00
-- url     : https://prove2.me/theorems/01748d07-3a83-5db0-abf3-cf6efb980548
-- title:
--   Link Prod: lnk point
-- statement:
--   The Link Prod construction uses the lnk point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodAllDataProductsEqFourierJacobiPeriod.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PeriodAllDataProductsEqFourierJacobiPeriod.lean#L35-L49

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiActionsMatchThroughLinkMap
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiKernelEqWeilRepresentationApply
import Definitions.hex_b5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaTensorRuleOrthogonalSumSource
import Definitions.hex_f2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepConjSourceLineEqTargetLine
import Definitions.hex_15.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianPair
import Definitions.hex_fd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinkedLineVectorsInvertibleOnThetaFunctionsStatement
import Definitions.hex_df.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodAllDataProductsEqFourierJacobiPeriod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.LinkProd
variable {D : D7}

theorem GlobalTheory.LinkProd.lnk_point {L L' : HSp D} {ζ : Fin L.rank → D.host.E} {ζ' : Fin L'.rank → D.host.E} (l : Lnk L ζ L' ζ')
    {W W₀ : HSp D} {ρ : ℕ} (d : HypDec W W₀ ρ) (n : GA D W) :
    l.κ W₀ (ptS d L' (zEll L' ρ ζ') n) = ptT d L (yZero L ρ ζ) n ∧
      cenT d L (yZero L ρ ζ) n = -cenS d L' (zEll L' ρ ζ') n := by sorry
