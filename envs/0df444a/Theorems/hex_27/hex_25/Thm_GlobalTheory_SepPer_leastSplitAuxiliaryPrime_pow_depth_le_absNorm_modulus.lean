-- Prove2me | Theorems.hex_27.hex_25.Thm_GlobalTheory_SepPer_leastSplitAuxiliaryPrime_pow_depth_le_absNorm_modulus
-- name    : GlobalTheory.SepPer.leastSplitAuxiliaryPrime_pow_depth_le_absNorm_modulus
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:06:39.886117+00:00
-- url     : https://prove2.me/theorems/27255439-0ee2-5cf1-8515-850d86c0c0f0
-- title:
--   Sep Per: least Split Auxiliary Prime pow depth le abs Norm modulus
-- statement:
--   The Sep Per construction uses the least Split Auxiliary Prime pow depth le abs Norm modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L42-L54

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer

theorem GlobalTheory.SepPer.leastSplitAuxiliaryPrime_pow_depth_le_absNorm_modulus {D : D7} {T : Type} {L : LevCh D T} (P : Places L) (sc : Consts) :
    q0 D ^ depth0 D sc.cDep sc.b ≤ Ideal.absNorm (P.modul sc) := by sorry
