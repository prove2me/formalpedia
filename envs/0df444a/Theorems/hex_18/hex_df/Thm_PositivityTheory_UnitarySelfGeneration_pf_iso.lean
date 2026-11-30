-- Prove2me | Theorems.hex_18.hex_df.Thm_PositivityTheory_UnitarySelfGeneration_pf_iso
-- name    : PositivityTheory.UnitarySelfGeneration.pf_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:57:11.293966+00:00
-- url     : https://prove2.me/theorems/18df4f71-1ccb-5255-80f8-58282eb7bb1a
-- title:
--   Unitary Self Generation: pf iso
-- statement:
--   The Unitary Self Generation construction uses the pf iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwPhiF.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwPhiF.lean#L9-L17

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_c9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwoModelsCommonCoverCompare
import Definitions.hex_4d.hex_89.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwPhiF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.pf_iso {X Y Z : Scheme.{0}} (s : X ⟶ Z) (t : Y ⟶ Z) (Φ : X ≅ X) (hΦ : Φ.hom ≫ s = s) :
    ∃ Ψ : pullback s t ≅ pullback s t, Ψ.hom ≫ pullback.fst s t = pullback.fst s t ≫ Φ.hom ∧
      Ψ.hom ≫ pullback.snd s t = pullback.snd s t := by sorry
