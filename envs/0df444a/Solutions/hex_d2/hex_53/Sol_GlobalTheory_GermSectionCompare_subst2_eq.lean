-- Prove2me | solution 1 for GlobalTheory.GermSectionCompare.subst2_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:37:23.301808+00:00
-- url     : https://prove2.me/submissions/a4c5d6d6-3249-4202-b37d-8b6abe86a2f7

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_GermSectionCompare_germCompOne_identityPoint_left
import Theorems.hex_18.hex_f7.Thm_GlobalTheory_GermSectionCompare_psTrunc_X_sub
import Theorems.hex_5f.hex_1b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jetMap_mk
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_dc.hex_0f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_power_series_in_fin_one
import Theorems.hex_56.hex_2a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_coeff_psTrunc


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
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {S : Type} [CommRing S] {d : ℕ}
namespace GlobalTheory.GermSectionCompare
theorem _root_.solution (m : ℕ) (A : Germ.Pt S 1 d) :
    subst2 m (Germ.pt S d 0) (Germ.comp1 A (Germ.pt S d 0)) = sL m A := by
  rw [germCompOne_identityPoint_left]
  apply jet_hom_ext
  rintro ⟨i, j⟩
  simp only [subst2, jetSubstPS, sL, jetSubstP, jetMap_mk, MvPolynomial.aeval_X]
  apply Ideal.Quotient.eq.2
  fin_cases i
  · have hc : MvPolynomial.constantCoeff (psTrunc m (MvPowerSeries.X ((0 : Fin 1), j) : Germ.PS S 1 d)) = 0 := by
      rw [MvPolynomial.constantCoeff_eq, Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun.coeff_psTrunc _ _ _ (by simp)]
      simp
    simpa [Germ.pt, hc] using psTrunc_X_sub (S := S) m ((0 : Fin 1), j)
  · simp [power_series_in_fin_one]
end GlobalTheory.GermSectionCompare
