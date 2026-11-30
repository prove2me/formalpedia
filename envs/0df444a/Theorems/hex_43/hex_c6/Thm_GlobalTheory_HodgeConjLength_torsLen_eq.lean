-- Prove2me | Theorems.hex_43.hex_c6.Thm_GlobalTheory_HodgeConjLength_torsLen_eq
-- name    : GlobalTheory.HodgeConjLength.torsLen_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:32.381461+00:00
-- url     : https://prove2.me/theorems/43c63cff-98b4-46b0-82b8-1167582e22dd
-- title:
--   Hodge Conj Length: tors Len eq
-- statement:
--   The Hodge Conj Length construction uses the tors Len eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L40-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean#L40-L66

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]

theorem GlobalTheory.HodgeConjLength.torsLen_eq (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hfg : LinearMap.ker g = LinearMap.range f) (hA : ∀ a : A, a ∈ torsion R A)
    (hC : ∀ c ∈ torsion R C, c ∈ LinearMap.range g) :
    Module.length R (torsion R B) =
      Module.length R (torsion R A) + Module.length R (torsion R C) := by sorry
