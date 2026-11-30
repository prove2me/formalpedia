-- Prove2me | solution 1 for GlobalTheory.ChainRule.sb_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:20.107693+00:00
-- url     : https://prove2.me/submissions/5b424e50-2079-481e-8bbd-23d624e83a46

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
import Theorems.hex_79.hex_f6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGF_jetSubstPS_X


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
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGF
variable {S : Type} [CommRing S] {d : ℕ}
variable {m n : ℕ} {a : Fin n → Pt S 1 d} (ha : ∀ i j, MvPowerSeries.constantCoeff (a i j) = 0)
include ha
namespace GlobalTheory.ChainRule
theorem _root_.solution (i : Fin n) (j : Fin d) :
    sb m a (Ideal.Quotient.mk _ (MvPolynomial.X (i, j))) = Formalism.L2.Pj.psJet m (a i j) := by
  rw [sb, jetSubstPS_X m (fun p : Fin n × Fin d => a p.1 p.2) (fun p => ha p.1 p.2) (i, j)]
end GlobalTheory.ChainRule
