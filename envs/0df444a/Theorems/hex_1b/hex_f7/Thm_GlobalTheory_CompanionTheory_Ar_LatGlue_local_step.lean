-- Prove2me | Theorems.hex_1b.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_local_step
-- name    : GlobalTheory.CompanionTheory.Ar.LatGlue.local_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:05:44.608875+00:00
-- url     : https://prove2.me/theorems/1bf7db06-2ecf-4c8b-9819-322bbff05f86
-- title:
--   Lat Glue: local step
-- statement:
--   The Lat Glue construction uses the local step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeGlueOverPrimes.lean#L234-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeGlueOverPrimes.lean#L234-L301

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.LatGlue.local_step [CharZero Ω] [IsLocallyNoetherian X] (hξ : IsCptGen ξ) (S : Finset ℕ) (L₀ M : Lat ξ E)
    (l r : ℕ) (V : Submodule Ω E) (hS : ∀ l ∈ S, l.Prime) (hl : l ∈ S)
    (H0 : L₀.IsVBOn {q | ∀ l ∈ S, ¬ InFibre ξ l q} r V)
    (Hl : M.IsVBOn {q | ∀ l' : ℕ, l'.Prime → l' ≠ l → ¬ InFibre ξ l' q} r V)
    (hag : ∀ q : Cpt ξ, (∀ l' : ℕ, l'.Prime → ¬ InFibre ξ l' q) → M q = L₀ q)
    (p : Cpt ξ) (hp : InFibre ξ l p) :
    ∃ U : X.Opens, p.1 ∈ U ∧ ∃ b : Fin r → E, Submodule.span Ω (Set.range b) = V ∧
      LinearIndependent Ω b ∧ ∀ q : Cpt ξ, q.1 ∈ U →
        (InFibre ξ l q → M q = Submodule.span (regAt ξ q) (Set.range b)) ∧
        (¬ InFibre ξ l q → (∀ n ∈ S, ¬ InFibre ξ n q) ∧
          L₀ q = Submodule.span (regAt ξ q) (Set.range b)) := by sorry
