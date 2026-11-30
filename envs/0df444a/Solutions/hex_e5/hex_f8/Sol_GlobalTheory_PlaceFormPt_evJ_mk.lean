-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.evJ_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:47:20.226135+00:00
-- url     : https://prove2.me/submissions/9f2417a4-3087-47df-ac3d-c2017d7cfdc5

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_6a.hex_09.Thm_GlobalTheory_PlaceFormPt_evJ_X
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution (α : κ → V) (hα : ∀ i, α i ∈ maximalIdeal V) (m : ℕ) (q : MvPolynomial κ V) :
    evJ α hα m (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (MvPolynomial.aeval α q) := by
  have : (evJ α hα m).comp (Ideal.Quotient.mkₐ V _) = (Ideal.Quotient.mkₐ V _).comp (MvPolynomial.aeval α) :=
    MvPolynomial.algHom_ext fun p => (evJ_X α hα m p).trans (by rw [AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl)
  exact AlgHom.congr_fun this q
end GlobalTheory.PlaceFormPt
