-- Prove2me | Theorems.hex_36.hex_bf.Thm_GlobalTheory_MixedTerm_DerLaw_sum_two_re_tauE
-- name    : GlobalTheory.MixedTerm.DerLaw.sum_two_re_tauE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:09:11.844141+00:00
-- url     : https://prove2.me/theorems/36bf5a59-1406-51b0-aa3b-18777cf3c6d3
-- title:
--   Der Law: sum two re tau E
-- statement:
--   The Der Law construction uses the sum two re tau E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelTermDerivAlongRationalPairing.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelTermDerivAlongRationalPairing.lean#L50-L54

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_44.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermDerivativeIsotropicDirectionStatement
import Definitions.hex_37.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermLinearThetaFunctionsStatement
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_32.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermDerivAlongRationalPairing
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open GlobalTheory GlobalTheory.MixedTerm GlobalTheory.MixedTerm.DerLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.MixedTerm.DerLaw.sum_two_re_tauE (D : D7) (e : D.host.E) :
    ∑ t, (((2 * (tauE D t e).re : ℝ)) : ℂ) = ((Algebra.trace ℚ D.host.E e : ℚ) : ℂ) := by sorry
