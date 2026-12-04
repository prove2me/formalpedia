-- Prove2me | Theorems.hex_1a.hex_38.Thm_PositivityTheory_Xgf_DPer_herm_split
-- name    : PositivityTheory.Xgf.DPer.herm_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:53:49.236477+00:00
-- url     : https://prove2.me/theorems/1a380698-2ea3-5b7b-a051-657fde577bdc
-- title:
--   DPer: herm split
-- statement:
--   The DPer construction uses the herm split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/HermSplit.lean#L24-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/HermSplit.lean#L24-L52

import Definitions.hex_65.hex_d8.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PerDiscrete
import Definitions.hex_af.hex_2d.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_HermSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.DPer
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {g : ℕ} {ty : Fin g → (E →+* ℂ)} {p q : ℕ} (hty : IsTypeFn H p q ty)
variable (G : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) E)

theorem PositivityTheory.Xgf.DPer.herm_split (z w : Fin g → ℂ) : hermForm (Hm hty G) z w = ∑ σ, Q hty G σ z w := by sorry
