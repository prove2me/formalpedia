-- Prove2me | Theorems.hex_01.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_chartMono_c4a5b89c464f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_chartMono_c4a5b89c464f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:11:46.514619+00:00
-- url     : https://prove2.me/theorems/013fd7f5-ecf0-4b9b-a4f5-3f9c9a11c72e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog chart Mono c4a5b89c464f: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Hom
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog chart Mono c4a5b89c464f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Sections Nonzero is Multi Homog chart Mono c4a5b89c464f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionsNonzero.lean#L61-L74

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_chartMono_c4a5b89c464f (c : ∀ k, ι k) (d : K → ℕ) : IsMultiHomog (chartMono c d) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionsNonzero».«isMultiHomog_chartMono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_chartMono_c4a5b89c464f
