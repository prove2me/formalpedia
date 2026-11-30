-- Prove2me | Theorems.hex_16.hex_52.Thm_UpperTheory_exists_homogeneous_lift_mod_ker_pow_succ_sup
-- name    : UpperTheory.exists_homogeneous_lift_mod_ker_pow_succ_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:17.842075+00:00
-- url     : https://prove2.me/theorems/16525070-fdfe-51ed-9230-9f86dc8af4ae
-- title:
--   Upper Theory: exists homogeneous lift mod ker pow succ sup
-- statement:
--   The Upper Theory construction uses the exists homogeneous lift mod ker pow succ sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsHomogeneousLiftModKerPowSuccSup.lean#L13-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsHomogeneousLiftModKerPowSuccSup.lean#L13-L90

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_f0.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsHomogeneousLiftModKerPowSuccSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg

theorem UpperTheory.exists_homogeneous_lift_mod_ker_pow_succ_sup :
    ∀ (O R : Type) [CommRing O] [IsDomain O] [CommRing R] [Algebra O R] (I : Ideal R) (x : R →ₐ[O] O) (n : ℕ) (t : Fin n → R), (∀ i, x (t i) = 0) → (∀ a, x a = 0 → ∃ (e : O) (o : Fin n → O), e ≠ 0 ∧ e • a - ∑ i, o i • t i ∈ RingHom.ker x ^ 2 ⊔ I) → ∀ (N : ℕ), ∀ a ∈ RingHom.ker x ^ N, ∃ (e : O) (h : MvPolynomial (Fin n) O), e ≠ 0 ∧ h.IsHomogeneous N ∧ e • a - MvPolynomial.aeval t h ∈ RingHom.ker x ^ (N + 1) ⊔ I := by sorry
