-- Prove2me | Theorems.hex_22.hex_98.Thm_GlobalTheory_CompanionTheory_PlaneSA_RegDense_qn_cay
-- name    : GlobalTheory.CompanionTheory.PlaneSA.RegDense.qn_cay
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:21:30.109629+00:00
-- url     : https://prove2.me/theorems/2298ca63-d012-57c4-b099-31a3b1821cff
-- title:
--   Reg Dense: qn cay
-- statement:
--   The Reg Dense construction uses the qn cay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionRegularDense.lean#L16-L23

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_48.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionRegularDense
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.CompanionTheory.PlaneSA.RegDense.qn_cay {F K : Type} [Field F] [Field K] [Algebra F K] (d β : F) (p q r n e : K)
    (hn : n = algebraMap F K d * p ^ 2 + algebraMap F K β * q ^ 2
      - algebraMap F K d * algebraMap F K β * r ^ 2)
    (h : 1 - e ^ 2 * n ≠ 0) : qn (cay d β p q r n e) = 1 := by sorry
