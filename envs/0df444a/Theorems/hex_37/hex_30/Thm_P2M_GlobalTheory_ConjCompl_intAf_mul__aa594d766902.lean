-- Prove2me | Theorems.hex_37.hex_30.Thm_P2M_GlobalTheory_ConjCompl_intAf_mul__aa594d766902
-- name    : P2M_GlobalTheory_ConjCompl_intAf_mul__aa594d766902
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:33:44.727587+00:00
-- url     : https://prove2.me/theorems/3730542a-b1a9-5eb6-9c4b-d07ac54ea14f
-- title:
--   P2 M Global Theory Conj Compl int Af mul  aa594d766902: P2 M Global Theory Conj Compl int Af mul  aa594d766902
-- statement:
--   The P2 M Global Theory Conj Compl int Af mul  aa594d766902 construction uses the P2 M Global Theory Conj Compl int Af mul  aa594d766902 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplementaryIdempotentInIntegralClosure.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplementaryIdempotentInIntegralClosure.lean#L23-L25

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesProductIdealProperOddCoprime
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NeZeroOfIsIdemAt
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryIdempotentInIntegralClosure
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.ConjCompl

theorem P2M_GlobalTheory_ConjCompl_intAf_mul__aa594d766902 {F : Type} [Field F] [NumberField F] {a b : Af F} (ha : a ∈ intAf F) (hb : b ∈ intAf F) :
    a * b ∈ intAf F := by sorry

alias «GlobalTheory».«ConjCompl».«intAf_mul'» := P2M_GlobalTheory_ConjCompl_intAf_mul__aa594d766902
