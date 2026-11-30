-- Prove2me | Theorems.hex_26.hex_1f.Thm_GlobalTheory_GradedBezout_sum_gradedQuotDeg_le
-- name    : GlobalTheory.GradedBezout.sum_gradedQuotDeg_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T15:49:26.788414+00:00
-- url     : https://prove2.me/theorems/261f5d55-be2f-50c4-8f3f-9021e3f9ad9f
-- title:
--   Graded Bezout: sum graded Quot Deg le
-- statement:
--   The Graded Bezout construction uses the sum graded Quot Deg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/RingKrullDimQuotientOfMemMinimalPrimesSup.lean#L532-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/RingKrullDimQuotientOfMemMinimalPrimesSup.lean#L532-L546

import Mathlib
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_e7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimQuotientOfMemMinimalPrimesSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Module DirectSum
open GlobalTheory
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] (𝒜 : ℕ → Submodule K T)
open GlobalTheory.GradedBezout
variable [GradedAlgebra 𝒜]
variable {𝒜}
variable {ι : Type*} [Finite ι] {x : ι → T} (hx : ∀ i, x i ∈ 𝒜 1)
  (hfin : Module.Finite (Algebra.adjoin K (Set.range x)) T)
include hx hfin

theorem GlobalTheory.GradedBezout.sum_gradedQuotDeg_le {P : Ideal T} [P.IsPrime] (hI : P.IsHomogeneous 𝒜) {e : ℕ}
    (he : ringKrullDim (T ⧸ P) = (e + 2 : ℕ)) {f : T} {a : ℕ} (hf : f ∈ 𝒜 a) (hfP : f ∉ P)
    (s : Finset (Ideal T)) (hs : ∀ Q ∈ s, Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes) :
    ∑ Q ∈ s, gradedQuotDeg 𝒜 e Q ≤ a * gradedQuotDeg 𝒜 (e + 1) P := by sorry
