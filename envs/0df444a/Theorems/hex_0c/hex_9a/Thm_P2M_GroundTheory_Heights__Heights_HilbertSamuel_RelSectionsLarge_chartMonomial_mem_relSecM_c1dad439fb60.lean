-- Prove2me | Theorems.hex_0c.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_chartMonomial_mem_relSecM_c1dad439fb60
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_chartMonomial_mem_relSecM_c1dad439fb60
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:24:53.792713+00:00
-- url     : https://prove2.me/theorems/0c9aa173-e12b-5191-adac-03a6e7e7f346
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Sections Large chart Monomial mem rel Sec M c1dad439fb60: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Sections Large chart Monomial me
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Sections Large chart Monomial mem rel Sec M c1dad439fb60 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Sections Large chart Monomial mem rel Sec M c1dad439fb60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelSectionsLarge.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelSectionsLarge.lean#L15-L25

import Mathlib
import Definitions.hex_ab.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSectionsLarge
import Definitions.hex_4a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelChartPoly
import Definitions.hex_b9.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelOneStep
import Definitions.hex_08.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelSectionsLarge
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelSectionsLarge

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_chartMonomial_mem_relSecM_c1dad439fb60 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (c0 : ∀ k, ι k) (b : K → ℕ) :
    ∏ k, y ⟨k, c0 k⟩ ^ b k ∈ relSecM R y b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelSectionsLarge».«chartMonomial_mem_relSecM» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_chartMonomial_mem_relSecM_c1dad439fb60
