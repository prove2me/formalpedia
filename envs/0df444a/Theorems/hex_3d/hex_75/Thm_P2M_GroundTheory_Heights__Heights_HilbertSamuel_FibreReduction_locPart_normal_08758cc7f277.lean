-- Prove2me | Theorems.hex_3d.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_locPart_normal_08758cc7f277
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_locPart_normal_08758cc7f277
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:42.428984+00:00
-- url     : https://prove2.me/theorems/3d75d2ee-c955-539c-bd38-8f704c288832
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction loc Part normal 08758cc7f277: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction loc Part normal 08758cc7f277
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction loc Part normal 08758cc7f277 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction loc Part normal 08758cc7f277 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L263-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L263-L284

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
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}
variable (y)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_locPart_normal_08758cc7f277 {T : Submonoid (MRingOver ℤ ι)} {a : K → ℤ}
    {x : LocalizedModule T (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) T a) :
    ∃ (F t : MRingOver ℤ ι) (e : K → ℕ) (ht : t ∈ T), IsMultiHomog t e ∧ ZeroOrHomog (a + fun k => (e k : ℤ)) F ∧
      x = LocalizedModule.mk (Ideal.Quotient.mk _ F) ⟨t, ht⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«locPart_normal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_locPart_normal_08758cc7f277
