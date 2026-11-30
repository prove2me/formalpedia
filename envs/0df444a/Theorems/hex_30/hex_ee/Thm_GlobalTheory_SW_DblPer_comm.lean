-- Prove2me | Theorems.hex_30.hex_ee.Thm_GlobalTheory_SW_DblPer_comm
-- name    : GlobalTheory.SW.DblPer.comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:43:04.282273+00:00
-- url     : https://prove2.me/theorems/30ee0657-0990-5d0b-a1e5-47d226e19868
-- title:
--   Dbl Per: comm
-- statement:
--   The Dbl Per construction uses the comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ConjKappa.lean#L78-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ConjKappa.lean#L78-L121

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHnStatement
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.SW.DblPer.comm (x₁ x₂ : Frame X.Ψ r) (τ : X.Ψ) (h₁ : (mat x₁ τ).det ≠ 0) (h₂ : (mat x₂ τ).det ≠ 0) :
    dg X * (aAnti X x₁ x₂ τ * (X.Gm.map τ.1)⁻¹ * (aLin X x₁ x₂ τ)ᵀ) =
      aAnti X x₁ x₂ τ * (X.Gm.map τ.1)⁻¹ * (aLin X x₁ x₂ τ)ᵀ * dg X := by sorry
