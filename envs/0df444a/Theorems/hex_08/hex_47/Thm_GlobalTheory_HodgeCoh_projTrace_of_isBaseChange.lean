-- Prove2me | Theorems.hex_08.hex_47.Thm_GlobalTheory_HodgeCoh_projTrace_of_isBaseChange
-- name    : GlobalTheory.HodgeCoh.projTrace_of_isBaseChange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:21.282395+00:00
-- url     : https://prove2.me/theorems/08478d76-b25a-5b85-ad62-11bf77c38ef5
-- title:
--   Hodge Coh: proj Trace of is Base Change
-- statement:
--   The Hodge Coh construction uses the proj Trace of is Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L37-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L37-L57

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M]
variable {R M}

theorem GlobalTheory.HodgeCoh.projTrace_of_isBaseChange {S N : Type*} [CommRing S] [Algebra R S] [AddCommGroup N]
    [Module R N] [Module S N] [IsScalarTower R S N] [Module.Finite S N] [Module.Projective S N]
    {l : M →ₗ[R] N} (hl : IsBaseChange S l) (φ : Module.End R M) (ψ : Module.End S N)
    (h : ∀ x, ψ (l x) = l (φ x)) : projTrace S N ψ = algebraMap R S (projTrace R M φ) := by sorry
