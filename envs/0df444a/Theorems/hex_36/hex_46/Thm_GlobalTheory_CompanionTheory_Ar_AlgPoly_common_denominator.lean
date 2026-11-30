-- Prove2me | Theorems.hex_36.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_common_denominator
-- name    : GlobalTheory.CompanionTheory.Ar.AlgPoly.common_denominator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:30:32.750129+00:00
-- url     : https://prove2.me/theorems/3646d80d-df0d-4b4c-aab5-2e07f23c3f4c
-- title:
--   Alg Poly: common denominator
-- statement:
--   The Alg Poly construction uses the common denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L99-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L99-L111

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.AlgPoly.common_denominator {y : (Σ k, ι k) → Ω} (hy : Birational y) (s : Finset Ω) :
    ∃ (b : K → ℕ) (H : MRing ι), IsMultiHomog H b ∧ aeval y H ≠ 0 ∧
      ∀ x ∈ s, ∃ g : MRing ι, IsMultiHomog g b ∧ aeval y g = x * aeval y H := by sorry
