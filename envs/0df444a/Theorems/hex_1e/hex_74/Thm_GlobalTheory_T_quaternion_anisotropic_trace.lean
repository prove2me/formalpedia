-- Prove2me | Theorems.hex_1e.hex_74.Thm_GlobalTheory_T_quaternion_anisotropic_trace
-- name    : GlobalTheory.T.quaternion_anisotropic_trace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:08:16.974414+00:00
-- url     : https://prove2.me/theorems/1e74f0fb-d919-5ceb-820b-354a0e727cee
-- title:
--   T: quaternion anisotropic trace
-- statement:
--   The T construction uses the quaternion anisotropic trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionAnisotropicTraceStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionAnisotropicTraceStatement.lean#L9-L12

import Mathlib
import Definitions.hex_c1.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionAnisotropicTrace
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_cd.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionAnisotropicTraceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quaternion_anisotropic_trace : ∀ {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F), (2 : K) ≠ 0 →
  (∀ x : Q d β K, qn x = 0 → x = 0) → ∀ b : Q d β K, qn b = 1 → b.re ^ 2 ≠ 1 →
  ∀ r : K, r ^ 2 ≠ (2 * b.re) ^ 2 - 4 := by sorry
