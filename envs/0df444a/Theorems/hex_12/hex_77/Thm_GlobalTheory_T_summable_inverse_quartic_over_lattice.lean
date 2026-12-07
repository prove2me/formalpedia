-- Prove2me | Theorems.hex_12.hex_77.Thm_GlobalTheory_T_summable_inverse_quartic_over_lattice
-- name    : GlobalTheory.T.summable_inverse_quartic_over_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:51.863168+00:00
-- url     : https://prove2.me/theorems/1277c920-efaa-53c4-b452-f165734010d2
-- title:
--   T: summable inverse quartic over lattice
-- statement:
--   The T construction uses the summable inverse quartic over lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableInverseQuarticOverLatticeStatement.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableInverseQuarticOverLatticeStatement.lean#L12-L14

import Mathlib
import Definitions.hex_2e.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLattice
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_3e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableInverseQuarticOverLatticeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.summable_inverse_quartic_over_lattice : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K → ∀ N : ℕ, N ≠ 0 →
  Summable (fun ξ : {ξ : K // ∃ a : 𝓞 K, (N : K) * ξ = a} => ((1 + ‖embC K ξ.1‖) ^ 4)⁻¹) := by sorry
