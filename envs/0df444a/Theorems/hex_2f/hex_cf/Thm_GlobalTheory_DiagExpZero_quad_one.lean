-- Prove2me | Theorems.hex_2f.hex_cf.Thm_GlobalTheory_DiagExpZero_quad_one
-- name    : GlobalTheory.DiagExpZero.quad_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:44.42716+00:00
-- url     : https://prove2.me/theorems/2fcfd960-200c-55aa-9ea9-effc110704f4
-- title:
--   Diag Exp Zero: quad one
-- statement:
--   The Diag Exp Zero construction uses the quad one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormEqZeroOfDiagExp.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormEqZeroOfDiagExp.lean#L31-L31

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormEqZeroOfDiagExp
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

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
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GCorCut Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DiagExpZero
open GlobalTheory.FrameTwistCompare (lin quad)
open MvPowerSeries (constantCoeff pderiv)
variable {S : Type} [CommRing S] {σ : Type}

theorem GlobalTheory.DiagExpZero.quad_one (v w : σ) : quad v w (1 : MvPowerSeries σ S) = 0 := by sorry
