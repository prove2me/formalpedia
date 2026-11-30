-- Prove2me | Theorems.hex_3a.hex_66.Thm_GlobalTheory_finite_projective_of_constant_fiber_rank
-- name    : GlobalTheory.finite_projective_of_constant_fiber_rank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:15:22.213438+00:00
-- url     : https://prove2.me/theorems/3a6617f3-38d2-575e-a381-46f46a64723e
-- title:
--   Global Theory: finite projective of constant fiber rank
-- statement:
--   The Global Theory construction uses the finite projective of constant fiber rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L224-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProjectiveCokerOfIsLocallyConstantFinrankRange.lean#L224-L249

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open Semicont
universe u v w

theorem GlobalTheory.finite_projective_of_constant_fiber_rank {R : Type*} [CommRing R] [IsReduced R] :
    (∀ {E F : Type w} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
      [Module.Finite R E] [Module.Projective R E] [Module.Finite R F] [Module.Projective R F]
      (φ : E →ₗ[R] F) (ρ : ℕ),
      (∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
        (LinearMap.range (φ.baseChange p.asIdeal.ResidueField)) = ρ) →
      (Module.Finite R (LinearMap.range φ) ∧ Module.Projective R (LinearMap.range φ)) ∧
      (Module.Finite R (LinearMap.ker φ) ∧ Module.Projective R (LinearMap.ker φ)) ∧
      (Module.Finite R (F ⧸ LinearMap.range φ) ∧ Module.Projective R (F ⧸ LinearMap.range φ)) ∧
      (∃ P : Submodule R E, IsCompl (LinearMap.ker φ) P) ∧
      (∃ Q : Submodule R F, IsCompl (LinearMap.range φ) Q) ∧
      (∀ p : PrimeSpectrum R, Module.rankAtStalk (LinearMap.range φ) p = ρ) ∧
      (∀ (S : Type u) (N : Type v) [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
        [Module S N] [IsScalarTower R S N], Bijective (LinearMap.tensorKer S N φ)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        (LinearMap.ker φ).baseChange S = LinearMap.ker (φ.baseChange S) ∧
          Injective ((LinearMap.ker φ).subtype.baseChange S)) ∧
    ∀ {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] (ρ : ℕ),
      (∀ p : PrimeSpectrum R,
        finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = ρ) →
      Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = ρ := by sorry
