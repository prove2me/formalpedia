-- Prove2me | Theorems.hex_05.hex_a3.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_valF_compat
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.valF_compat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:28:47.573139+00:00
-- url     : https://prove2.me/theorems/05a3c880-0ad6-578d-8e3a-f3374e4da3d5
-- title:
--   Unit Product Combination: val F compat
-- statement:
--   The Unit Product Combination construction uses the val F compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L17-L21

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {H : LB M.Z}

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.valF_compat (u : H.Sec) {i j : H.ι} (h : ((H.U i ⊓ H.U j : M.Z.Opens) : Set M.Z).Nonempty) :
    valF M.pt (H.U i) (u.f i) = valF M.pt (H.U i ⊓ H.U j) (H.g i j).val * valF M.pt (H.U j) (u.f j) := by sorry
