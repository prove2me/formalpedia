-- Prove2me | Theorems.hex_04.hex_16.Thm_GlobalTheory_CompanionTheory_GL2Factorization_EmRCont_continuous_emR_val
-- name    : GlobalTheory.CompanionTheory.GL2Factorization.EmRCont.continuous_emR_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:50:57.814481+00:00
-- url     : https://prove2.me/theorems/041649f9-f4f5-5075-b1fc-98f31901b8a1
-- title:
--   Em RCont: continuous em R val
-- statement:
--   The Em RCont construction uses the continuous em R val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRealEmbeddingGL3.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousRealEmbeddingGL3.lean#L54-L61

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_98.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealEmbeddingGL3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Factorization GlobalTheory.CompanionTheory.GL2Factorization.EmRCont

theorem GlobalTheory.CompanionTheory.GL2Factorization.EmRCont.continuous_emR_val : Continuous fun h : GL (Fin 2) ℝ => (GL2LocalData.emR h).val := by sorry
