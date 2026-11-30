-- Prove2me | Theorems.hex_3d.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_X_mem_mCoordIdeal_b9f048888b0a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_X_mem_mCoordIdeal_b9f048888b0a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:09:42.918747+00:00
-- url     : https://prove2.me/theorems/3d715e1c-8664-5494-9524-7f71ab8ef408
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero X mem m Coord Ideal b9f048888b0a: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero X mem m Coord Idea
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero X mem m Coord Ideal b9f048888b0a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero X mem m Coord Ideal b9f048888b0a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L93-L97

import Mathlib
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_X_mem_mCoordIdeal_b9f048888b0a (y : (Σ k, ι k) → Ω) (p : Σ k, ι k) (h0 : y p = 0) :
    (X p : MRing ι) ∈ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«X_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_X_mem_mCoordIdeal_b9f048888b0a
