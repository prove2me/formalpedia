-- Prove2me | Theorems.hex_03.hex_2f.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_quartic_ne_zero
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegDense.quartic_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:21:01.624144+00:00
-- url     : https://prove2.me/theorems/032fae82-50eb-4326-8511-dc4eac5f0cf0
-- title:
--   Reg Dense: quartic ne zero
-- statement:
--   The Reg Dense construction uses the quartic ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L96-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L96-L124

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.RegDense
open scoped Polynomial

theorem GlobalTheory.CompanionTheory.PlaneSA.RegDense.quartic_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (A B D : K) (hD : D ≠ 0) :
    quartic A B D ≠ 0 := by sorry
