-- Prove2me | Theorems.hex_3a.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_eval_rename_old_2ce0c803d47e
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_eval_rename_old_2ce0c803d47e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:44.442113+00:00
-- url     : https://prove2.me/theorems/3a164cf9-02e6-59d7-9ba9-bb62cfe8b8de
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Sections eval rename old 2ce0c803d47e: P2 M Ground Theory Heights  Heights Targets Lift Block Sections eval rename old 2ce0c803d47e
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Sections eval rename old 2ce0c803d47e construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Sections eval rename old 2ce0c803d47e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L91-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockSections.lean#L91-L94

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_eval_rename_old_2ce0c803d47e {r : ℕ} (z : (Σ k, addIdx ι r k) → ℂ) (g : MRing ι) :
    eval z (map (Int.castRingHom ℂ) (rename (oldEmb r) g)) = eval (basePart₂ z) (map (Int.castRingHom ℂ) g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockSections».«eval_rename_old» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_eval_rename_old_2ce0c803d47e
