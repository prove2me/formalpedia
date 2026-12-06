-- Prove2me | Theorems.hex_15.hex_51.Thm_GlobalTheory_HatNF_basicLiftAll_zero
-- name    : GlobalTheory.HatNF.basicLiftAll_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:59:32.56232+00:00
-- url     : https://prove2.me/theorems/1551ea53-8a3a-59a2-8e3f-536d39699dd0
-- title:
--   Hat NF: basic Lift All zero
-- statement:
--   The Hat NF construction uses the basic Lift All zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BasicOperatorsPolynomialLiftNoInversePower.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BasicOperatorsPolynomialLiftNoInversePower.lean#L20-L26

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_8f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPolyDiffOpRadialPartEqShiftedOperatorStatement
import Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MirrorTodaRadialOperatorPolynomialCoefficientLifStatement
import Definitions.hex_02.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftConjLastMinorMulRadialPairTermStatement
import Definitions.hex_82.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombinationStatement
import Definitions.hex_7d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BasicOperatorsPolynomialLiftNoInversePower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory

theorem GlobalTheory.HatNF.basicLiftAll_zero : BasicLiftAll (fun _ => 0) := by sorry
