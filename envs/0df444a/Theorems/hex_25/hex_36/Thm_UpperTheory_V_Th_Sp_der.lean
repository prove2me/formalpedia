-- Prove2me | Theorems.hex_25.hex_36.Thm_UpperTheory_V_Th_Sp_der
-- name    : UpperTheory.V.Th.Sp.der
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:32:18.703373+00:00
-- url     : https://prove2.me/theorems/2536a73f-7319-4afa-9938-abefdefde420
-- title:
--   Sp: der
-- statement:
--   The Sp construction uses the der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/ImportsAlt.lean#L5-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/ImportsAlt.lean#L5-L61

import Mathlib
import Definitions.hex_72.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial

theorem UpperTheory.V.Th.Sp.der :
    ∀ (O S T M X : Type) [CommRing O] [CommRing S] [CommRing T] [Algebra O S] [Algebra O T] [AddCommGroup M] [Module S M] [Module T M] [SMulCommClass S T M] [AddCommGroup X] [Module O X] (th : S →ₐ[O] O) (x : T →ₐ[O] O) (ell : S →ₗ[O] X) (lam : M →+ O) (Φ : M →+ X) (t : T) (v : M), (∀ (o : O) (m : M), algebraMap O S o • m = algebraMap O T o • m) → ell 1 = 0 → (∀ (σ : S) m, lam (σ • m) = th σ * lam m) → (∀ (σ : S) m, Φ (σ • m) = th σ • Φ m + lam m • ell σ) → (∀ a, x a = 0 → ∀ m : M, (t * a) • m ∈ (RingHom.ker th • ⊤ : Submodule S M)) → ∃ del : T →ₗ[O] X, (∀ a b, del (a * b) = x a • del b + x b • del a) ∧ (∀ (τ : T) (σ : S), (∀ m : M, τ • m = σ • m) → x τ = th σ → del τ = lam ((t * t) • v) • ell σ) ∧ ∀ a, x a = 0 → (∀ m : M, (t * a) • m = 0) → del a = 0 := by sorry
