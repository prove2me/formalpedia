-- Prove2me | Theorems.hex_1a.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_TowerPropA_mono_spMap_ringOfIntegers
-- name    : GlobalTheory.CompanionTheory.Ar.TowerPropA.mono_spMap_ringOfIntegers
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:12.129163+00:00
-- url     : https://prove2.me/theorems/1a8897c7-f5a4-5894-b602-9e812c0d47ab
-- title:
--   Tower Prop A: mono sp Map ring Of Integers
-- statement:
--   The Tower Prop A construction uses the mono sp Map ring Of Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerOriginVectorBundle.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/TowerOriginVectorBundle.lean#L21-L24

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_23.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeTieGaloisStatement
import Definitions.hex_f5.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGenericStatement
import Definitions.hex_c6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootModelOriginCompatibilityStatement
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeDivisorsOfOmegaBundleStatement
import Definitions.hex_f5.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerOriginVectorBundle
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerPropA

theorem GlobalTheory.CompanionTheory.Ar.TowerPropA.mono_spMap_ringOfIntegers (F : Type) [Field F] [NumberField F] :
    Mono (spMap (algebraMap (𝓞 F) F)) := by sorry
