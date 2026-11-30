-- Prove2me | Theorems.hex_14.hex_5e.Thm_GlobalTheory_CompanionTheory_PlaneSA_closure_SAQ_mul
-- name    : GlobalTheory.CompanionTheory.PlaneSA.closure_SAQ_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:02:40.450493+00:00
-- url     : https://prove2.me/theorems/145e2ad0-08eb-58d9-a88a-ddf32b4a9138
-- title:
--   Plane SA: closure SAQ mul
-- statement:
--   The Plane SA construction uses the closure SAQ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrongApproxClosureMul.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrongApproxClosureMul.lean#L36-L39

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA

theorem GlobalTheory.CompanionTheory.PlaneSA.closure_SAQ_mul : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (s : Pl F),
    ∀ x ∈ closure (SAQ d β s), ∀ y ∈ closure (SAQ d β s), x * y ∈ closure (SAQ d β s) := by sorry
