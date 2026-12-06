-- Prove2me | Theorems.hex_41.hex_ac.Thm_GlobalTheory_CompanionTheory_TemperedCore_exists_lFactors_unitary
-- name    : GlobalTheory.CompanionTheory.TemperedCore.exists_lFactors_unitary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:14:15.46408+00:00
-- url     : https://prove2.me/theorems/41ac2f83-8488-5d4d-a9be-fcbb9b98be36
-- title:
--   Tempered Core: exists l Factors unitary
-- statement:
--   The Tempered Core construction uses the exists l Factors unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedLanglandsFactorsSquareIntegrable.lean#L19-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TemperedLanglandsFactorsSquareIntegrable.lean#L19-L98

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_38.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitPowTendstoZeroStatement
import Definitions.hex_19.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterNormEqPowStatement
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocleStatement
import Definitions.hex_35.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLtOneOfPowTendstoZeroStatement
import Definitions.hex_09.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentLtOfPrecedesStatement
import Definitions.hex_ea.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterExistsStatement
import Definitions.hex_06.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdLeRevEqProdGeStatement
import Definitions.hex_a5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetAntitoneEnumerationStatement
import Definitions.hex_04.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AntitoneWeightedSumZeroStatement
import Definitions.hex_7e.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedLanglandsFactorsSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TemperedCore

theorem GlobalTheory.CompanionTheory.TemperedCore.exists_lFactors_unitary : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], Zc.LSocleGL k → Zl.CasselmanNecTemp k → Zc.LSegExists k → ∀ (𝔪 : Multiset (Segment k)) (N : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), 1 ≤ N → IsSmooth π → π.IsIrreducible → IsTemperedCoeff π → IsL 𝔪 π → ∃ (h : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), LFactors 𝔪 x ∧ ∀ (a : Fin h) (t : kˣ) (c : ℂ), Zl.ScalarBy (x a) t c → ‖c‖ = 1 := by sorry
