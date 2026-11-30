-- Prove2me | Theorems.hex_31.hex_59.Thm_GlobalTheory_CMModel_intV_average
-- name    : GlobalTheory.CMModel.intV_average
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:05.895333+00:00
-- url     : https://prove2.me/theorems/31599240-15c2-5267-a641-9fb67efa43ce
-- title:
--   CMModel: int V average
-- statement:
--   The CMModel construction uses the int V average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassCoeffsIntegralAverageChangeOfVariable.lean#L20-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassCoeffsIntegralAverageChangeOfVariable.lean#L20-L57

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_e0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSlopeMemStatement
import Definitions.hex_3b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassCoeffsIntegralAverageChangeOfVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped BigOperators
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.intV_average (V : ValuationSubring ℂ) (a₄ a₆ r s t : ℂ) (u : ℂˣ) (ι : Type) [Fintype ι]
    (X Y : ι → ℂ)
    (h : IntV V ((⟨u, r, s, t⟩ : VariableChange ℂ) • (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)))
    (hc : V.valuation (Fintype.card ι : ℂ) = 1)
    (hX : ∀ i, (X i - r) / (u : ℂ) ^ 2 ∈ V)
    (hY : ∀ i, (Y i - t - s * (X i - r)) / (u : ℂ) ^ 3 ∈ V)
    (h2 : ∀ i, V.valuation (2 * Y i) = V.valuation (u : ℂ) ^ 3) :
    IntV V ((⟨u, (∑ i, X i) / Fintype.card ι,
      (∑ i, (3 * X i ^ 2 + a₄) / (2 * Y i)) / Fintype.card ι,
      (∑ i, Y i) / Fintype.card ι⟩ : VariableChange ℂ) •
      (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve ℂ)) := by sorry
