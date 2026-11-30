-- Prove2me | Theorems.hex_29.hex_d5.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_continuousAt_cay
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegDense.continuousAt_cay
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:06:56.687761+00:00
-- url     : https://prove2.me/theorems/29d5d35c-7c11-5247-b62a-d38e5e9b490d
-- title:
--   Reg Dense: continuous At cay
-- statement:
--   The Reg Dense construction uses the continuous At cay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L74-L84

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

theorem GlobalTheory.CompanionTheory.PlaneSA.RegDense.continuousAt_cay {F K : Type} [Field F] [Field K] [Algebra F K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] (d β : F) (p q r n : K) :
    ContinuousAt (fun e : K => cay d β p q r n e) 0 := by sorry
