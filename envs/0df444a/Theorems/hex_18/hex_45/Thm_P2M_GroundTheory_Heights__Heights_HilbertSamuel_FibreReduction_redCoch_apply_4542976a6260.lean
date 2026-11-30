-- Prove2me | Theorems.hex_18.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_apply_4542976a6260
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_apply_4542976a6260
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:10:10.656318+00:00
-- url     : https://prove2.me/theorems/184533bf-bc67-5314-95d3-562e805bc5c4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Coch apply 4542976a6260: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Coch apply 4542976a6260
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Coch apply 4542976a6260 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Coch apply 4542976a6260 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsReductionComplex.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsReductionComplex.lean#L95-L98

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreSectionLift
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_apply_4542976a6260 (y : (Σ k, ι k) → Ω) (p n : ℕ)
    (w : KH.CechC ℤ ι (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ) n) (I : KH.Cell K ι n) :
    redCoch y p n w I = redLoc y p I.1 (w I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«redCoch_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redCoch_apply_4542976a6260
