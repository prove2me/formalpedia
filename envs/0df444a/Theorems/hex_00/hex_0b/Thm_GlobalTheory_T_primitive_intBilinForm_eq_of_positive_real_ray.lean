-- Prove2me | Theorems.hex_00.hex_0b.Thm_GlobalTheory_T_primitive_intBilinForm_eq_of_positive_real_ray
-- name    : GlobalTheory.T.primitive_intBilinForm_eq_of_positive_real_ray
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:45:04.074979+00:00
-- url     : https://prove2.me/theorems/000b72dc-fcb5-535d-b918-157041606d68
-- title:
--   T: primitive int Bilin Form eq of positive real ray
-- statement:
--   The T construction uses the primitive int Bilin Form eq of positive real ray property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveIntBilinFormEqOfPositiveRealRayStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveIntBilinFormEqOfPositiveRealRayStatement.lean#L6-L9

import Mathlib
import Definitions.hex_e7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveIntBilinFormEqOfPositiveRealRay
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_40.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveIntBilinFormEqOfPositiveRealRayStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primitive_intBilinForm_eq_of_positive_real_ray : ∀ {X : Type} [AddCommGroup X] (x y : LinearMap.BilinForm ℤ X) (d : ℝ), 0 < d →
  (∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = x → k = 1) → (∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = y → k = 1) →
  toReal x = d • toReal y → x = y ∧ d = 1 := by sorry
