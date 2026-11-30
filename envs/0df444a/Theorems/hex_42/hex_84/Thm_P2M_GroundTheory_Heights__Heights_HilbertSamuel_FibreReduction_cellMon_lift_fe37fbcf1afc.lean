-- Prove2me | Theorems.hex_42.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_cellMon_lift_fe37fbcf1afc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_cellMon_lift_fe37fbcf1afc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:36.426566+00:00
-- url     : https://prove2.me/theorems/4284f476-8cc2-5ff5-af46-0c1d35ef81dd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction cell Mon lift fe37fbcf1afc: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction cell Mon lift fe37fbcf1afc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction cell Mon lift fe37fbcf1afc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction cell Mon lift fe37fbcf1afc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L60-L71

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
variable (p : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_cellMon_lift_fe37fbcf1afc {S : Type} [CommRing S] {I : ∀ k, Finset (ι k)} {t : MRingOver S ι}
    (ht : t ∈ KH.cellMon S I) : ∃ d, t = monomial d 1 ∧ (monomial d 1 : MRingOver ℤ ι) ∈ KH.cellMon ℤ I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«cellMon_lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_cellMon_lift_fe37fbcf1afc
