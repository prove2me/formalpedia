-- Prove2me | Theorems.hex_0e.hex_b9.Thm_GlobalTheory_GLm_TailClass_blockDiagExtendByIdentity_conj_lowerRight_apply
-- name    : GlobalTheory.GLm.TailClass.blockDiagExtendByIdentity_conj_lowerRight_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:18:50.807822+00:00
-- url     : https://prove2.me/theorems/0eb90e77-2e77-5bff-b7ac-d7dfc9be2f41
-- title:
--   Tail Class: block Diag Extend By Identity conj lower Right apply
-- statement:
--   The Tail Class construction uses the block Diag Extend By Identity conj lower Right apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsMirabolicConjInvariantTwistedTailMeanFun.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsMirabolicConjInvariantTwistedTailMeanFun.lean#L47-L49

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_a7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsMirabolicConjInvariantTwistedTailMeanFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TailClass
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {m k : ℕ}

theorem GlobalTheory.GLm.TailClass.blockDiagExtendByIdentity_conj_lowerRight_apply (A B : Mt g m) (X : Mt g (m + k)) (i j : Fin k) :
    (dM k A * X * dM k B) (Fin.natAdd m i) (Fin.natAdd m j) = X (Fin.natAdd m i) (Fin.natAdd m j) := by sorry
