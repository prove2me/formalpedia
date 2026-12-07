-- Prove2me | Theorems.hex_30.hex_1c.Thm_GlobalTheory_CompanionTheory_KirTorus_mul_sub_one_mem
-- name    : GlobalTheory.CompanionTheory.KirTorus.mul_sub_one_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:46.707376+00:00
-- url     : https://prove2.me/theorems/301c1a37-cbb7-59ba-8db3-4e7d7ee8ebe8
-- title:
--   Kir Torus: mul sub one mem
-- statement:
--   The Kir Torus construction uses the mul sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneSubInvMemIff.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneSubInvMemIff.lean#L38-L45

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_0a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneSubInvMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KirTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.KirTorus.mul_sub_one_mem {x y : F} {n : ℕ} (hn : 1 ≤ n) (hx : x - 1 ∈ valBall F (n : ℤ))
    (hy : y - 1 ∈ valBall F (n : ℤ)) : x * y - 1 ∈ valBall F (n : ℤ) := by sorry
