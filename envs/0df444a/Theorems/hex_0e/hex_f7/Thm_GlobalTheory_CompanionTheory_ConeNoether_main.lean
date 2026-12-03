-- Prove2me | Theorems.hex_0e.hex_f7.Thm_GlobalTheory_CompanionTheory_ConeNoether_main
-- name    : GlobalTheory.CompanionTheory.ConeNoether.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:46.472628+00:00
-- url     : https://prove2.me/theorems/0ef7ac69-8709-5bb2-97fa-2e1bfc7f71fd
-- title:
--   Cone Noether: main
-- statement:
--   The Cone Noether construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L218-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NoetherNormalizationHomogeneous.lean#L218-L247

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeNoether

theorem GlobalTheory.CompanionTheory.ConeNoether.main : ∀ (K : Type) [Field K] [Infinite K] (N : ℕ)
    (I : Ideal (MvPolynomial (Fin (N + 1)) K)), I ≠ ⊤ →
    (∀ f ∈ I, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ I) →
    ∃ (e m : ℕ) (y : Fin m → MvPolynomial (Fin (N + 1)) K), 0 < e ∧
      (∀ i, (y i).IsHomogeneous e) ∧
      AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (y i)) ∧
      Module.Finite (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (y i)))
        (MvPolynomial (Fin (N + 1)) K ⧸ I) := by sorry
