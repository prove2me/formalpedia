-- Prove2me | Theorems.hex_19.hex_0f.Thm_GlobalTheory_EulerLocVol_tprod_locFactor_bound
-- name    : GlobalTheory.EulerLocVol.tprod_locFactor_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:36:43.255076+00:00
-- url     : https://prove2.me/theorems/190fbf01-b7ce-4d80-a5a8-1a3855cfe7fe
-- title:
--   Euler Loc Vol: tprod loc Factor bound
-- statement:
--   The Euler Loc Vol construction uses the tprod loc Factor bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorProductBound.lean#L73-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorProductBound.lean#L73-L155

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
import Definitions.hex_59.hex_bc.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_ExistsPrimeAbsNormOfHasDirichletDensity
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorLowerBoundStatement
import Definitions.hex_2c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
open GlobalTheory GlobalTheory.EulerLocVol

theorem GlobalTheory.EulerLocVol.tprod_locFactor_bound : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ), 2 ≤ r →
    Multipliable (locFactor E r) → 0 < ∏' v, locFactor E r v ∧
      (∏' v, locFactor E r v)⁻¹ ≤ (∏ i ∈ Finset.Icc 2 r, ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ i) ^ fdeg E := by sorry
