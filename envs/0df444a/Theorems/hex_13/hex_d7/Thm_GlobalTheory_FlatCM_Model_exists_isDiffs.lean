-- Prove2me | Theorems.hex_13.hex_d7.Thm_GlobalTheory_FlatCM_Model_exists_isDiffs
-- name    : GlobalTheory.FlatCM.Model.exists_isDiffs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:44.570786+00:00
-- url     : https://prove2.me/theorems/13d72a42-fa1b-5eca-96a5-ee266da0f477
-- title:
--   Model: exists is Diffs
-- statement:
--   The Model construction uses the exists is Diffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L114-L120

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.Model
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ}

theorem GlobalTheory.FlatCM.Model.exists_isDiffs (hU : ThetaUnifAV) (hL : Out.Laws) {p q : ℕ} (X : CMObj H K ρ σ₁ p q) :
    ∃ (FP : GenFib (X.A true).pol) (FQ : GenFib (X.A false).pol) (FB : GenFib X.B.pol)
      (MP : Fin p → ((Fin FP.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)))
      (MQ : Fin q → ((Fin FQ.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K))), IsDiffs FP FQ FB MP MQ := by sorry
