-- Prove2me | Theorems.hex_06.hex_b3.Thm_GlobalTheory_CompanionTheory_WS_InnTorus_mul_mul_unif_zpow_mem_iff
-- name    : GlobalTheory.CompanionTheory.WS.InnTorus.mul_mul_unif_zpow_mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:09:46.764756+00:00
-- url     : https://prove2.me/theorems/06b354ad-3875-5990-bab7-3626aae0d811
-- title:
--   Inn Torus: mul mul unif zpow mem iff
-- statement:
--   The Inn Torus construction uses the mul mul unif zpow mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralLatticeTorusFormula.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralLatticeTorusFormula.lean#L44-L49

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLatticeTorusFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS
open GlobalTheory.CompanionTheory.WS.InnTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WS.InnTorus.mul_mul_unif_zpow_mem_iff {u : F} (hu : u ≠ 0) (y : F) (k : ℤ) :
    u * y * (GLnLocal.uniformizer F : F) ^ k ∈ valBall F 0 ↔ y ∈ valBall F (-ord u - k) := by sorry
