-- Prove2me | Theorems.hex_1b.hex_83.Thm_GlobalTheory_Semicont_grauert_linearMap_homology
-- name    : GlobalTheory.Semicont.grauert_linearMap_homology
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:57:58.171712+00:00
-- url     : https://prove2.me/theorems/1b8364dd-8e56-5770-a33f-5f37ddfec8ec
-- title:
--   Semicont: grauert linear Map homology
-- statement:
--   The Semicont construction uses the grauert linear Map homology property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L309-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L309-L331

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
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
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

theorem GlobalTheory.Semicont.grauert_linearMap_homology [IsReduced R] [Module.Finite R M₀]
    [Module.Finite R M₁] [Module.Projective R M₁] [Module.Finite R M₂] [Module.Projective R M₂]
    (f : M₀ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      (LinearMap.ker (g.baseChange p.asIdeal.ResidueField) ⧸
        (LinearMap.range (f.baseChange p.asIdeal.ResidueField)).submoduleOf
          (LinearMap.ker (g.baseChange p.asIdeal.ResidueField)))) :
    Module.Finite R (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ∧
    Module.Projective R (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ∧
    ∀ (S : Type*) [CommRing S] [Algebra R S],
      ∃ e : S ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[S]
          LinearMap.ker (g.baseChange S) ⧸
            (LinearMap.range (f.baseChange S)).submoduleOf (LinearMap.ker (g.baseChange S)),
        ∀ (a : S) (x : LinearMap.ker g), e (a ⊗ₜ Submodule.Quotient.mk x) =
          Submodule.Quotient.mk ⟨a ⊗ₜ (x : M₁), by simp⟩ := by sorry
