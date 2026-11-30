-- Prove2me | Theorems.hex_0c.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_dual_integral_of_saturated_free_part
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_dual_integral_of_saturated_free_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:47:36.739794+00:00
-- url     : https://prove2.me/theorems/0c0e661b-0b55-4b26-8651-de9a318cc68d
-- title:
--   Flat: exists dual integral of saturated free part
-- statement:
--   The Flat construction uses the exists dual integral of saturated free part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeSpanIntersectionBasis.lean#L7-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeSpanIntersectionBasis.lean#L7-L78

import Mathlib
import Definitions.hex_dc.hex_10.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalRingModTEmbedsStrictHenselian
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSpanIntersectionBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_dual_integral_of_saturated_free_part :
    ∀ (V C : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field C] [Algebra V C]
      [IsFractionRing V C] (W : Type) [AddCommGroup W] [Module C W] [Module V W]
      [IsScalarTower V C W] [FiniteDimensional C W] (Lie : Submodule V W) (n : ℕ) (w : Fin n → W),
      Lie.FG → Submodule.span C (Lie : Set W) = ⊤ → LinearIndependent C w →
      (∀ y, y ∈ Submodule.span V (Set.range w) ↔ y ∈ Lie ∧ y ∈ Submodule.span C (Set.range w)) →
      ∀ j, ∃ φ : Module.Dual C W, (∀ y ∈ Lie, φ y ∈ (algebraMap V C).range) ∧
        ∀ k, φ (w k) = if k = j then 1 else 0 := by sorry
