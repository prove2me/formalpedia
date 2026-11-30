-- Prove2me | Theorems.hex_2a.hex_00.Thm_P2M_GlobalTheory_T_isAdicComplete_of_padicCoeff__f7b035381c42
-- name    : P2M_GlobalTheory_T_isAdicComplete_of_padicCoeff__f7b035381c42
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:10.459544+00:00
-- url     : https://prove2.me/theorems/2a00acb2-504f-5dd2-aaf2-7702fce81670
-- title:
--   P2 M Global Theory T is Adic Complete of padic Coeff  f7b035381c42: P2 M Global Theory T is Adic Complete of padic Coeff  f7b035381c42
-- statement:
--   The P2 M Global Theory T is Adic Complete of padic Coeff  f7b035381c42 construction uses the P2 M Global Theory T is Adic Complete of padic Coeff  f7b035381c42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteOfPadicCoeffStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsAdicCompleteOfPadicCoeffStatement.lean#L11-L12

import Mathlib
import Definitions.hex_90.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfPadicCoeff
import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_33.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfPadicCoeffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.LocDualInt
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isAdicComplete_of_padicCoeff__f7b035381c42 : ∀ {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O], PadicCoeff p O → IsAdicComplete (IsLocalRing.maximalIdeal O) O := by sorry

alias «GlobalTheory».«T».«isAdicComplete_of_padicCoeff'» := P2M_GlobalTheory_T_isAdicComplete_of_padicCoeff__f7b035381c42
