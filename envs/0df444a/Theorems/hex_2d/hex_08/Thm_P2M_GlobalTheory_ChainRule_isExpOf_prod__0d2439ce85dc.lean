-- Prove2me | Theorems.hex_2d.hex_08.Thm_P2M_GlobalTheory_ChainRule_isExpOf_prod__0d2439ce85dc
-- name    : P2M_GlobalTheory_ChainRule_isExpOf_prod__0d2439ce85dc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:46.713232+00:00
-- url     : https://prove2.me/theorems/2d08e607-b942-54fb-b1af-1380816ee65a
-- title:
--   P2 M Global Theory Chain Rule is Exp Of prod  0d2439ce85dc: P2 M Global Theory Chain Rule is Exp Of prod  0d2439ce85dc
-- statement:
--   The P2 M Global Theory Chain Rule is Exp Of prod  0d2439ce85dc construction uses the P2 M Global Theory Chain Rule is Exp Of prod  0d2439ce85dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicValueNormalisedPullbackChainRule.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicValueNormalisedPullbackChainRule.lean#L44-L57

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_7c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValPullbackMonomial
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_c4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueNormalisedPullbackChainRule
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.ChainRule
open GlobalTheory.FrameGeo GlobalTheory.FramePull ReciprocityTheory.ChartRestriction.G.TB
variable {S : Type} [CommRing S] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable [Algebra ℚ S] {B : FB S d O} {h : PS S 2 d}

theorem P2M_GlobalTheory_ChainRule_isExpOf_prod__0d2439ce85dc (hh : B.IsCanonGauge S h) (b c : O) (n : ℕ) :
    IsExpOf (∏ i ∈ Finset.range n, ev ![B.A.act b, B.A.act ((i : O) * c), B.A.act c] B.ph2)
      ((n : S) • ev ![B.actK S b, B.actK S c] h - ev ![B.actK S b, B.actK S ((n : O) * c)] h +
        ev ![B.actK S b, B.actK S 0] h) := by sorry

alias «GlobalTheory».«ChainRule».«isExpOf_prod'» := P2M_GlobalTheory_ChainRule_isExpOf_prod__0d2439ce85dc
