-- Prove2me | Theorems.hex_06.hex_92.Thm_GlobalTheory_CompanionTheory_PlaneSA_MemConj_continuousAt_qinv
-- name    : GlobalTheory.CompanionTheory.PlaneSA.MemConj.continuousAt_qinv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:05:17.400634+00:00
-- url     : https://prove2.me/theorems/06924a3b-d058-5bf4-9e57-3e8966d86e60
-- title:
--   Mem Conj: continuous At qinv
-- statement:
--   The Mem Conj construction uses the continuous At qinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosureConjugationInvariant.lean#L140-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosureConjugationInvariant.lean#L140-L146

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6f.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureConjugationInvariant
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.MemConj
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.MemConj.continuousAt_qinv {K : Type} [Field K] [Algebra F K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] {e : Q d β K} (h : qn e ≠ 0) : ContinuousAt qinv e := by sorry
