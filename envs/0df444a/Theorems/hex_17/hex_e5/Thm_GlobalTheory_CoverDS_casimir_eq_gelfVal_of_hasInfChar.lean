-- Prove2me | Theorems.hex_17.hex_e5.Thm_GlobalTheory_CoverDS_casimir_eq_gelfVal_of_hasInfChar
-- name    : GlobalTheory.CoverDS.casimir_eq_gelfVal_of_hasInfChar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:17:51.080295+00:00
-- url     : https://prove2.me/theorems/17e53c90-87bb-5789-b9a7-4367357d98a3
-- title:
--   Cover DS: casimir eq gelf Val of has Inf Char
-- statement:
--   The Cover DS construction uses the casimir eq gelf Val of has Inf Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CasimirEqGelfandValueOfInfinitesimalCharacter.lean#L24-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CasimirEqGelfandValueOfInfinitesimalCharacter.lean#L24-L58

import Mathlib
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixUnitDerivativeDiscreteSeriesMatrixCoeffStatement
import Definitions.hex_ce.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoverFactoringRepresentationUnitaryGroupDictionaStatement
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_62.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CasimirEqGelfandValueOfInfinitesimalCharacter
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
open GlobalTheory GlobalTheory.CoverDS

theorem GlobalTheory.CoverDS.casimir_eq_gelfVal_of_hasInfChar : ∀ (p q n : ℕ) (e : Ix p q ≃ Fin n) (ε : Fin n → Bool) (T : GrpData p q) (R : DSRep T) (σ : Matrix (Fin n) (Fin n) ℂ → (R.U.H →L[ℂ] R.U.H)), BlockOrd e ε → Factors R.U e σ → ∀ χ : Fin n → ℂ, GlobalTheory.Dec.HasInfChar ε χ σ → ∀ v, casimir R.HK.act v = GlobalTheory.Dec.gelfVal χ 2 • v := by sorry
