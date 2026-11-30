-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.coord_ext_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:55:58.763366+00:00
-- url     : https://prove2.me/submissions/f0737ea6-1602-422d-8680-656ec25e5d20

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_6a.hex_09.Thm_GlobalTheory_PlaceFormPt_evJ_X
import Theorems.hex_c5.hex_69.Thm_GlobalTheory_PlaceFormPt_coord_iff
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_ae.hex_d7.Thm_GlobalTheory_existsUnique_factor_stalk
import Theorems.hex_60.hex_42.Thm_GlobalTheory_ne_top_of_isHausdorff
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_82.hex_7b.Thm_P2M_GlobalTheory_adicLevel__closedPoint_ce2e53ef22fe
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
variable [IsAdicComplete (maximalIdeal V) V]
omit [GrpObj G]
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution {z : GlobalTheory.PowGerm.JetPts G κ} {a a' : Sp V ⟶ G.left} {α α' : κ → V}
    (hα : ∀ i, α i ∈ maximalIdeal V) (hα' : ∀ i, α' i ∈ maximalIdeal V) (h : Coord z a α) (h' : Coord z a' α')
    {K : Type} [CommRing K] (i : V →+* K) (hi : Function.Injective i) (e : spMap i ≫ a = spMap i ≫ a') : a = a' := by
  have hI := GlobalTheory.ne_top_of_isHausdorff (maximalIdeal V)
  have e0 : evJ α hα 0 = evJ α' hα' 0 := Chart.jet_ext fun p => (evJ_X α hα 0 p).trans
    ((Ideal.Quotient.eq.2 (by rw [zero_add, pow_one]; exact sub_mem (hα p) (hα' p))).trans (evJ_X α' hα' 0 p).symm)
  have h0 : GlobalTheory.adicLevelι (maximalIdeal V) (0 + 1) ≫ a' = GlobalTheory.adicLevelι (maximalIdeal V) (0 + 1) ≫ a :=
    ((coord_iff hα').1 h' 0).trans (by rw [← e0]; exact ((coord_iff hα).1 h 0).symm)
  have hx : a' (closedPoint V) = a (closedPoint V) := by
    rw [← GlobalTheory.adicLevelι_closedPoint hI 0]
    refine (Scheme.Hom.comp_apply _ _ _).symm.trans (Eq.trans ?_ (Scheme.Hom.comp_apply _ _ _))
    rw [h0]
  obtain ⟨φ, hφ, -⟩ := GlobalTheory.existsUnique_factor_stalk a rfl
  obtain ⟨φ', hφ', -⟩ := GlobalTheory.existsUnique_factor_stalk a' hx
  have : φ = φ' := by
    ext1
    refine RingHom.ext fun b => hi ?_
    have h1 : spMap i ≫ Spec.map φ = spMap i ≫ Spec.map φ' := by
      rw [← cancel_mono (G.left.fromSpecStalk _), Category.assoc, Category.assoc, hφ, hφ', e]
    rw [← Spec.map_comp, ← Spec.map_comp] at h1
    exact congr($(Spec.map_injective h1).hom b)
  rw [← hφ', ← this, hφ]
end GlobalTheory.PlaceFormPt
