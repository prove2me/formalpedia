-- Prove2me | Theorems.hex_34.hex_fa.Thm_GlobalTheory_FibreCorr_pow_le_approxIdeal
-- name    : GlobalTheory.FibreCorr.pow_le_approxIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:18:23.453903+00:00
-- url     : https://prove2.me/theorems/34fa23df-bbb4-52e8-99d5-c3d508044be9
-- title:
--   Fibre Corr: pow le approx Ideal
-- statement:
--   The Fibre Corr construction uses the pow le approx Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonUnitAtOfNotIsUnit.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonUnitAtOfNotIsUnit.lean#L121-L125

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_8f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonUnitAtOfNotIsUnit
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.FibreCorr
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M₁ M : RatModel o Ω} {π : M.Z ⟶ M₁.Z}
variable (hπ : M₁.IsHom M (AlgHom.id o Ω) π)
variable {hπ}

theorem GlobalTheory.FibreCorr.pow_le_approxIdeal (U : M.Z.Opens) (D : EffCartierData M.Z) (z : M₁.Z) (e : ℕ) :
    maximalIdeal (M₁.O z) ^ e ≤ approxIdeal hπ U D z e := by sorry
