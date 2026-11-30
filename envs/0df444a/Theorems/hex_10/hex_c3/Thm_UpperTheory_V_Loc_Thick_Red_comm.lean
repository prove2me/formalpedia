-- Prove2me | Theorems.hex_10.hex_c3.Thm_UpperTheory_V_Loc_Thick_Red_comm
-- name    : UpperTheory.V.Loc.Thick.Red.comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:41.172982+00:00
-- url     : https://prove2.me/theorems/10c37072-b1f0-4782-a09d-c36cd27af9ae
-- title:
--   Red: comm
-- statement:
--   The Red construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L226-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TypeDeformAlg.lean#L226-L232

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable {X X' : Type} [AddCommGroup X] [Module B X] [Module Q X] [AddCommGroup X'] [Module E X'] [Module Q X']
  {p : X →ₗ[Q] X'} {Λ : (B →ₗ[E] E) → X →ₗ[Q] X'}
variable [IsScalarTower Q B X] [IsScalarTower Q E X']
omit [Algebra Q E] [Algebra Q B] [IsScalarTower Q E B] [IsScalarTower Q B X] [IsScalarTower Q E X']

theorem UpperTheory.V.Loc.Thick.Red.comm (h : Red π p Λ) (g : X →ₗ[B] X) (g' : X' →ₗ[E] X') (hg : ∀ x, p (g x) = g' (p x))
    {f : B →ₗ[E] E} {J : Ideal B} (hf : ∀ j ∈ J, ∀ a, f (a * j) = π a * f j)
    {y : X} (hy : y ∈ (J • ⊤ : Submodule B X)) : Λ f (g y) = g' (Λ f y) := by sorry
