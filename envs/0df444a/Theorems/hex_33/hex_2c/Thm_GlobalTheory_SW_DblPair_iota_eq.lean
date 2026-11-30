-- Prove2me | Theorems.hex_33.hex_2c.Thm_GlobalTheory_SW_DblPair_iota_eq
-- name    : GlobalTheory.SW.DblPair.iota_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:43:25.681768+00:00
-- url     : https://prove2.me/theorems/332cd05b-7f31-5183-b625-c642c4807d84
-- title:
--   Dbl Pair: iota eq
-- statement:
--   The Dbl Pair construction uses the iota eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L235-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L235-L247

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.SW.DblPair.iota_eq (γ₁ γ₂ : GL (Fin r) E) : iota X γ₁ γ₂ = Matrix.fromBlocks
    ((2 : E)⁻¹ • ((γ₁⁻¹).1ᵀ + (γ₂⁻¹).1ᵀ)) ((X.κ0 / 4 / 2) • (((γ₁⁻¹).1ᵀ - (γ₂⁻¹).1ᵀ) * X.Gm))
    ((2 * (X.κ0 / 4))⁻¹ • (X.Gm⁻¹ * ((γ₁⁻¹).1ᵀ - (γ₂⁻¹).1ᵀ)))
    ((2 : E)⁻¹ • (X.Gm⁻¹ * ((γ₁⁻¹).1ᵀ + (γ₂⁻¹).1ᵀ) * X.Gm)) := by sorry
