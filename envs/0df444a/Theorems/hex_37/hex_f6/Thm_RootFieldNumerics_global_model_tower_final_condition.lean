-- Prove2me | Theorems.hex_37.hex_f6.Thm_RootFieldNumerics_global_model_tower_final_condition
-- name    : RootFieldNumerics.global_model_tower_final_condition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:16:38.957907+00:00
-- url     : https://prove2.me/theorems/37f66310-766c-5926-bf3d-3acfab1d3a14
-- title:
--   Root Field Numerics: global model tower final condition
-- statement:
--   The Root Field Numerics construction uses the global model tower final condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GlobalModelTowerFinalCondition.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GlobalModelTowerFinalCondition.lean#L32-L34

import Definitions.hex_6b.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootFlatOnHodgeOf
import Definitions.hex_e4.hex_5f.Def_Development_WeilBound_CoreStatements_FlagImmersions_CptEx
import Definitions.hex_0a.hex_a6.Def_Development_WeilBound_CoreStatements_FlagImmersions_HostRd
import Definitions.hex_c6.hex_b4.Def_Development_WeilBound_CoreStatements_FlagImmersions_RangeSubIff
import Definitions.hex_2c.hex_7f.Def_Development_WeilBound_CoreStatements_FlagImmersions_UnitAtOfSpan
import Definitions.hex_95.hex_0e.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsLiftGenFibre
import Definitions.hex_0c.hex_9a.Def_Development_WeilBound_CoreStatements_FlagImmersions_MemGenFibre
import Definitions.hex_67.hex_70.Def_Development_WeilBound_CoreStatements_FlagImmersions_ValAtOfExtends
import Definitions.hex_fb.hex_53.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsIntProj
import Definitions.hex_45.hex_85.Def_Development_WeilBound_CoreStatements_FlagImmersions_LocalCmpOf
import Definitions.hex_dd.hex_f1.Def_Development_WeilBound_CoreStatements_FlagImmersions_LogIdealNonpos
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_df.hex_9e.Def_Development_WeilBound_CoreStatements_FlagImmersions_GlobalModelTowerFinalCondition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0a.hex_c1.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_bad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
open RootFieldNumerics

theorem RootFieldNumerics.global_model_tower_final_condition : Fl.FlatDegree → Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)] (T : RootTower (CMType H) (D.p + D.q)) (o : GoodOrigin Y T) (II : IntersectionSystem), IsGlobal Xo l c Y → o.Extra → IsFullIntersectionSystem II → 1 ≤ D.p → 1 ≤ D.q → ∀ a τ, ∃ R : Flat.RootFlat (T.M 2 a) τ, Flat.NearRecord (D.p + D.q) T.bad (hostRd E) (hostLval H) R.ht := by sorry
