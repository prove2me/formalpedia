-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_P_Ch_one_69b45adf29f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:29.402268+00:00
-- url     : https://prove2.me/submissions/64376061-e55f-489a-b278-5ac901f8a9e8

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_63.hex_c2.Thm_P2M_ChowFormHeightComparison__CF_P_isUnit_germ_8f3e6b33c28c
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
namespace ChowFormHeightComparison₂.CF.P
namespace Ch
theorem _root_.solution (h : Ch p s k t) (hB : B.IsLB) : t k = 1 := by
  apply TopCat.Presheaf.section_ext Z.sheaf
  intro z hz
  have hzc : z ∈ (⨆ i, B.U i) := by
    rw [hB.cover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hzc
  have hg := h.germ hz hi k
  have hu := (isUnit_germ (u := s k) hi).mp hz
  change (Z.presheaf.germ _ z hz).hom (t k) = (Z.presheaf.germ _ z hz).hom 1
  rw [map_one]
  exact (hu.mul_right_cancel (by rw [one_mul]; exact hg)).symm
end Ch
end ChowFormHeightComparison₂.CF.P
