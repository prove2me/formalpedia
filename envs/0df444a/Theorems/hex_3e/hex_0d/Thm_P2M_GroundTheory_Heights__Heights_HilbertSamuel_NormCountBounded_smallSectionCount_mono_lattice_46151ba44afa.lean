-- Prove2me | Theorems.hex_3e.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_mono_lattice_46151ba44afa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_mono_lattice_46151ba44afa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:37.058639+00:00
-- url     : https://prove2.me/theorems/3e0d6ce7-c82b-5329-9110-6ad072a527bd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded small Section Count mono lattice 46151ba44afa: P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded small Section
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded small Section Count mono lattice 46151ba44afa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded small Section Count mono lattice 46151ba44afa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L64-L75

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_mono_lattice_46151ba44afa {P : ℕ → Ω → Prop} {La La' : ℕ → AddSubgroup Ω} {τ : ℕ} (hle : La τ ≤ La' τ)
    (hfin : {s : La' τ | P τ (s : Ω)}.Finite) : smallSectionCount P La τ ≤ smallSectionCount P La' τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormCountBounded».«smallSectionCount_mono_lattice» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_smallSectionCount_mono_lattice_46151ba44afa
