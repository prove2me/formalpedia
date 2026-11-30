-- Prove2me | Theorems.hex_46.hex_88.Thm_GlobalTheory_GLm_TailClass_entN_blockDiagExtendByIdentity_conj_lowerRight
-- name    : GlobalTheory.GLm.TailClass.entN_blockDiagExtendByIdentity_conj_lowerRight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:30:40.727983+00:00
-- url     : https://prove2.me/theorems/46880713-ae90-4db7-8c2f-f9a1fcccf674
-- title:
--   Tail Class: ent N block Diag Extend By Identity conj lower Right
-- statement:
--   The Tail Class construction uses the ent N block Diag Extend By Identity conj lower Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsMirabolicConjInvariantTwistedTailMeanFun.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsMirabolicConjInvariantTwistedTailMeanFun.lean#L51-L58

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

theorem GlobalTheory.GLm.TailClass.entN_blockDiagExtendByIdentity_conj_lowerRight (A B : Mt g m) (X : Mt g (m + k)) (i j : ℕ) (hi : m ≤ i) (hj : m ≤ j) :
    entN (dM k A * X * dM k B) i j = entN X i j := by sorry
