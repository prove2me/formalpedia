-- Prove2me | Theorems.hex_24.hex_90.Thm_GlobalTheory_DualTwist_dualPair_apply
-- name    : GlobalTheory.DualTwist.dualPair_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:42:31.06093+00:00
-- url     : https://prove2.me/theorems/2490dd58-18e5-5f8b-84e7-080d160c9541
-- title:
--   Dual Twist: dual Pair apply
-- statement:
--   The Dual Twist construction uses the dual Pair apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTateTwistDualPerfectPairing.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTateTwistDualPerfectPairing.lean#L61-L61

import Mathlib
import Definitions.hex_88.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrystallineCocycles
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTateTwistDualPerfectPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.HyodoDef GlobalTheory.Pst TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.DualTwist
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l)
  {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V]

theorem GlobalTheory.DualTwist.dualPair_apply (x : V) (y : Fin (finrank ℚ_[l] V) → ℚ_[l]) : dualPair x y = dualEquiv y x := by sorry
