-- Prove2me | Theorems.hex_2f.hex_a3.Thm_GlobalTheory_SW_DblPer_lin_coord
-- name    : GlobalTheory.SW.DblPer.lin_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:43:15.865132+00:00
-- url     : https://prove2.me/theorems/2fa31167-3794-5bc2-8656-380f95a01f9a
-- title:
--   Dbl Per: lin coord
-- statement:
--   The Dbl Per construction uses the lin coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ConjKappa.lean#L123-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ConjKappa.lean#L123-L149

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

theorem GlobalTheory.SW.DblPer.lin_coord (x₁ x₂ : Frame X.Ψ r) (τ : X.Ψ) (v₁ v₂ : Fin r → E) :
    (fun a : Fin r => if (a : ℕ) < X.p0 then conj (per X x₂ v₂ (τ, a)) else per X x₁ v₁ (τ, a)) =
      (2⁻¹ : ℂ) • (aLin X x₁ x₂ τ *ᵥ (Data.emb τ.1 v₁ + Data.emb τ.1 v₂) +
        (dg X * aLin X x₁ x₂ τ) *ᵥ (Data.emb τ.1 v₁ - Data.emb τ.1 v₂)) := by sorry
