-- Prove2me | Theorems.hex_34.hex_72.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_exists_regular
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegDense.exists_regular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:06:58.63926+00:00
-- url     : https://prove2.me/theorems/34724698-02eb-5808-a16a-b6ae48a15668
-- title:
--   Reg Dense: exists regular
-- statement:
--   The Reg Dense construction uses the exists regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L25-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L25-L51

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

theorem GlobalTheory.CompanionTheory.PlaneSA.RegDense.exists_regular {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F)
    (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (hb : β ≠ 0) :
    ∃ b : Q d β K, qn b = 1 ∧ b.re ^ 2 ≠ 1 := by sorry
