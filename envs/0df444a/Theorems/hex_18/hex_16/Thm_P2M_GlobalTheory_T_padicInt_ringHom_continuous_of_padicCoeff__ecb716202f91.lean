-- Prove2me | Theorems.hex_18.hex_16.Thm_P2M_GlobalTheory_T_padicInt_ringHom_continuous_of_padicCoeff__ecb716202f91
-- name    : P2M_GlobalTheory_T_padicInt_ringHom_continuous_of_padicCoeff__ecb716202f91
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:18:55.775231+00:00
-- url     : https://prove2.me/theorems/1816f2c0-1117-4150-acd5-6024a0b65dc1
-- title:
--   P2 M Global Theory T padic Int ring Hom continuous of padic Coeff  ecb716202f91: P2 M Global Theory T padic Int ring Hom continuous of padic Coeff  ecb716202f91
-- statement:
--   The P2 M Global Theory T padic Int ring Hom continuous of padic Coeff  ecb716202f91 construction uses the P2 M Global Theory T padic Int ring Hom continuous of padic Coeff  ecb716202f91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntRingHomContinuousOfPadicCoeffStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntRingHomContinuousOfPadicCoeffStatement.lean#L11-L12

import Mathlib
import Definitions.hex_e7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntRingHomContinuousOfPadicCoeff
import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_89.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntRingHomContinuousOfPadicCoeffStatement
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

theorem P2M_GlobalTheory_T_padicInt_ringHom_continuous_of_padicCoeff__ecb716202f91 : ∀ {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O], PadicCoeff p O → ∀ φ : ℤ_[p] →+* O, Continuous φ := by sorry

alias «GlobalTheory».«T».«padicInt_ringHom_continuous_of_padicCoeff'» := P2M_GlobalTheory_T_padicInt_ringHom_continuous_of_padicCoeff__ecb716202f91
