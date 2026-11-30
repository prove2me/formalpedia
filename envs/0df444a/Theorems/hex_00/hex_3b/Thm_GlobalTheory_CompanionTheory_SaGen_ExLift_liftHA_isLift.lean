-- Prove2me | Theorems.hex_00.hex_3b.Thm_GlobalTheory_CompanionTheory_SaGen_ExLift_liftHA_isLift
-- name    : GlobalTheory.CompanionTheory.SaGen.ExLift.liftHA_isLift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:13:16.018309+00:00
-- url     : https://prove2.me/theorems/003becdb-2d1e-5002-a45b-db3f43d8992b
-- title:
--   Ex Lift: lift HA is Lift
-- statement:
--   The Ex Lift construction uses the lift HA is Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsContinuousLocalLift.lean#L192-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsContinuousLocalLift.lean#L192-L197

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_7c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ExLift
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]

theorem GlobalTheory.CompanionTheory.SaGen.ExLift.liftHA_isLift (P : PlaceMap F K) (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) :
    IsLift P σ J (liftHA P σ J) := by sorry
