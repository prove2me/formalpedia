-- Prove2me | Theorems.hex_10.hex_04.Thm_GlobalTheory_SW_Lev_cong_lin
-- name    : GlobalTheory.SW.Lev.cong_lin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:22:19.816375+00:00
-- url     : https://prove2.me/theorems/1004bf4f-1a72-5c2f-a812-968419d72532
-- title:
--   Lev: cong lin
-- statement:
--   The Lev construction uses the cong lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L404-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelStructureProperties.lean#L404-L410

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)

theorem GlobalTheory.SW.Lev.cong_lin {𝔪 : Ideal (𝓞 E)} {γ : GL (Fin r) E} {s : 𝓞 E}
    (hs : IsCoprime (Ideal.span {s}) 𝔪) (h : ∀ v ∈ X.Λ, s • lin γ v ∈ X.Λ) {u v : Fin r → E}
    (H : Cong X 𝔪 u v) : Cong X 𝔪 (lin γ u) (lin γ v) := by sorry
