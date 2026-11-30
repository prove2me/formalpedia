-- Prove2me | Theorems.hex_44.hex_e3.Thm_GlobalTheory_CompanionTheory_CentralExp_continuous_scalarGL
-- name    : GlobalTheory.CompanionTheory.CentralExp.continuous_scalarGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:35:15.787171+00:00
-- url     : https://prove2.me/theorems/44e38d64-cc95-57b5-98ad-3b5d24169abe
-- title:
--   Central Exp: continuous scalar GL
-- statement:
--   The Central Exp construction uses the continuous scalar GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralCharacterNormEqPow.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralCharacterNormEqPow.lean#L12-L22

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_ea.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterExistsStatement
import Definitions.hex_52.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealExponentAbsSmoothCharacterLocalField
import Definitions.hex_74.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterNormEqPow
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CentralExp

theorem GlobalTheory.CompanionTheory.CentralExp.continuous_scalarGL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) :
    Continuous (Matrix.GeneralLinearGroup.scalar (Fin n) : kˣ →* GL (Fin n) k) := by sorry
