-- Prove2me | Theorems.hex_31.hex_da.Thm_GlobalTheory_FlatCM_Model_idx_span
-- name    : GlobalTheory.FlatCM.Model.idx_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:52.855899+00:00
-- url     : https://prove2.me/theorems/31da7839-4e20-5aec-862c-9718c908b036
-- title:
--   Model: idx span
-- statement:
--   The Model construction uses the idx span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L64-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L64-L84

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
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K]

theorem GlobalTheory.FlatCM.Model.idx_span {m : ℕ} (b : Fin m → V) (hb : exteriorPower.ιMulti K m b ≠ 0) (c : Matrix (Fin m) (Fin m) (𝓞 K)) :
    idx K m (Submodule.span (𝓞 K) (Set.range b)) (Submodule.span (𝓞 K) (Set.range fun i => ∑ j, c i j • b j)) =
      Ideal.span {c.det} := by sorry
