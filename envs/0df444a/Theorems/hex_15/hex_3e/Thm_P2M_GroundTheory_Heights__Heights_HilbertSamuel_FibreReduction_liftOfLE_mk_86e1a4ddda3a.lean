-- Prove2me | Theorems.hex_15.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_liftOfLE_mk_86e1a4ddda3a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_liftOfLE_mk_86e1a4ddda3a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:34.993299+00:00
-- url     : https://prove2.me/theorems/153e2f87-24e3-5e0d-9fef-72b945b5132e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction lift Of LE mk 86e1a4ddda3a: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction lift Of LE mk 86e1a4ddda3a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction lift Of LE mk 86e1a4ddda3a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction lift Of LE mk 86e1a4ddda3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L127-L130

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_liftOfLE_mk_86e1a4ddda3a {S : Type} [CommRing S] {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M]
    {T T' : Submonoid (MRingOver S ι)} (h : T ≤ T') (m : M) (t : T) :
    LocalizedModule.liftOfLE T T' h (LocalizedModule.mk m t) = LocalizedModule.mk m (⟨t.1, h t.2⟩ : T') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«liftOfLE_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_liftOfLE_mk_86e1a4ddda3a
