-- Prove2me | Theorems.hex_35.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_monomial_one_of_zmod_971defb50c45
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_monomial_one_of_zmod_971defb50c45
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:29.109257+00:00
-- url     : https://prove2.me/theorems/351438f4-93cc-5bb9-ae26-fe775b79cfc9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction homog monomial one of zmod 971defb50c45: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction homog monomial one of zmo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction homog monomial one of zmod 971defb50c45 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction homog monomial one of zmod 971defb50c45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L77-L81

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_monomial_one_of_zmod_971defb50c45 [Fact p.Prime] {d : (Σ k, ι k) →₀ ℕ} {e : K → ℕ}
    (h : IsMultiHomog (monomial d 1 : MRingOver (ZMod p) ι) e) : IsMultiHomog (monomial d 1 : MRingOver ℤ ι) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«homog_monomial_one_of_zmod» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_homog_monomial_one_of_zmod_971defb50c45
