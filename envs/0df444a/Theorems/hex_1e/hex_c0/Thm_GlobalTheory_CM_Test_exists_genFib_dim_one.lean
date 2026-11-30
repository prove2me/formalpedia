-- Prove2me | Theorems.hex_1e.hex_c0.Thm_GlobalTheory_CM_Test_exists_genFib_dim_one
-- name    : GlobalTheory.CM.Test.exists_genFib_dim_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:16:52.29314+00:00
-- url     : https://prove2.me/theorems/1ec0c03b-4030-5036-846a-0a7b7dc44e39
-- title:
--   Test: exists gen Fib dim one
-- statement:
--   The Test construction uses the exists gen Fib dim one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/CmHostBarHalfIntegerGenerator.lean#L158-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/CMLattices/CmHostBarHalfIntegerGenerator.lean#L158-L190

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CM.Test.exists_genFib_dim_one (hB : Out.PolBaseChangeSt) (hC : CMCurve) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (P : Out.PolAV (Sp (𝓞 M))) (F : GenFib P), F.P₀.g = 1 := by sorry
