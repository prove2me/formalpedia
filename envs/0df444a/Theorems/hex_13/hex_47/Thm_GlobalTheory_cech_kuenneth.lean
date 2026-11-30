-- Prove2me | Theorems.hex_13.hex_47.Thm_GlobalTheory_cech_kuenneth
-- name    : GlobalTheory.cech_kuenneth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T07:48:03.537713+00:00
-- url     : https://prove2.me/theorems/13475a75-31a1-4604-8f3c-5adfb39d7d97
-- title:
--   Global Theory: cech kuenneth
-- statement:
--   The Global Theory construction uses the cech kuenneth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RangeRestrictCompSubtypeOfOrthogonalOfNe.lean#L675-L702
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/RangeRestrictCompSubtypeOfOrthogonalOfNe.lean#L675-L702

import Mathlib
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RangeRestrictCompSubtypeOfOrthogonalOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits HomologicalComplex TensorProduct
universe v u
open GlobalTheory
open GlobalTheory.Cube Finset.HasAntidiagonal Module
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] [Finite ι] [Finite κ] {K : Type u} [Field K]

theorem GlobalTheory.cech_kuenneth (A : Cube.{v} ι K) (B : Cube.{v} κ K)
    (hA : ∀ p, Module.Finite K ((cechComplex A).homology p))
    (hB : ∀ q, Module.Finite K ((cechComplex B).homology q)) (n : ℕ) :
    Module.Finite K ((cubeComplex (trunc₂ (extTensor A B))).homology (n + 2)) ∧
      finrank K ((cubeComplex (trunc₂ (extTensor A B))).homology (n + 2)) = ∑ x ∈ antidiagonal n,
        finrank K ((cechComplex A).homology x.1) * finrank K ((cechComplex B).homology x.2) := by sorry
