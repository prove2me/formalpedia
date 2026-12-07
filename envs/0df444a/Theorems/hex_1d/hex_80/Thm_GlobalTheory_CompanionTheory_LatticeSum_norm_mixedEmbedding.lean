-- Prove2me | Theorems.hex_1d.hex_80.Thm_GlobalTheory_CompanionTheory_LatticeSum_norm_mixedEmbedding
-- name    : GlobalTheory.CompanionTheory.LatticeSum.norm_mixedEmbedding
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:37.199009+00:00
-- url     : https://prove2.me/theorems/1d80378f-6713-5229-8991-d874c453f747
-- title:
--   Lattice Sum: norm mixed Embedding
-- statement:
--   The Lattice Sum construction uses the norm mixed Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableInverseQuarticOverLattice.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableInverseQuarticOverLattice.lean#L23-L32

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLattice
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeSum
open NumberField.mixedEmbedding
open scoped Classical

theorem GlobalTheory.CompanionTheory.LatticeSum.norm_mixedEmbedding (K : Type) [Field K] [NumberField K] (h2 : Module.finrank ℚ K = 2)
    (hc : IsTotallyComplex K) (x : K) : ‖mixedEmbedding K x‖ = ‖embC K x‖ := by sorry
