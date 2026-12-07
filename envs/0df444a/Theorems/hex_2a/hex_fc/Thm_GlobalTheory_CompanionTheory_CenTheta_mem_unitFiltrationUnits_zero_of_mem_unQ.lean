-- Prove2me | Theorems.hex_2a.hex_fc.Thm_GlobalTheory_CompanionTheory_CenTheta_mem_unitFiltrationUnits_zero_of_mem_unQ
-- name    : GlobalTheory.CompanionTheory.CenTheta.mem_unitFiltrationUnits_zero_of_mem_unQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:05.256228+00:00
-- url     : https://prove2.me/theorems/2afc7acd-3b8e-5894-9540-ae4689f56b5e
-- title:
--   Cen Theta: mem unit Filtration Units zero of mem un Q
-- statement:
--   The Cen Theta construction uses the mem unit Filtration Units zero of mem un Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCentralScalarsTrivial.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedCentralScalarsTrivial.lean#L19-L32

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_12.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSphericalNumberField
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedUnramifiedHypothesis
import Definitions.hex_b7.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCentralScalarsTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.CenTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CenTheta

theorem GlobalTheory.CompanionTheory.CenTheta.mem_unitFiltrationUnits_zero_of_mem_unQ {v : Pl} {a : (Qv v)ˣ} (ha : a ∈ unQ v) :
    a ∈ unitFiltrationUnits (Qv v) 0 := by sorry
