-- Prove2me | Theorems.hex_22.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_I2_ChA_emb_comb
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ChA.emb_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:04:27.304488+00:00
-- url     : https://prove2.me/theorems/22454149-c5cd-5955-8dcc-b44871d3b300
-- title:
--   Ch A: emb comb
-- statement:
--   The Ch A construction uses the emb comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/EmbComb.lean#L11-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/EmbComb.lean#L11-L70

import Definitions.hex_78.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_NormProjectionSq
import Definitions.hex_f4.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_EmbComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ChA
open NumberField.InfinitePlace Classical

theorem ReciprocityTheory.ChartRestriction.G.I2.ChA.emb_comb [IsCMField E] (σ : E →+* ℂ) (c : ℂ) :
    ∃ r : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℝ, ∀ τ : E →+* ℂ,
      ∑ i, (r i : ℂ) * τ (RingOfIntegers.basis E i : E) =
        if τ = σ then c else if τ = ComplexEmbedding.conjugate σ then (starRingEnd ℂ) c else 0 := by sorry
