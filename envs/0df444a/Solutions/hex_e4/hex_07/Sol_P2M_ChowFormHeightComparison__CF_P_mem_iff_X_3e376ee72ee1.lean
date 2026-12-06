-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_P_mem_iff_X_3e376ee72ee1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:54.55377+00:00
-- url     : https://prove2.me/submissions/e1b4061e-e1a7-46fb-ad32-f43d73a09677

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_1f.hex_22.Thm_P2M_ChowFormHeightComparison__CF_P_mem_qOf_04aafe1b277e
import Theorems.hex_5a.hex_28.Thm_P2M_ChowFormHeightComparison__CF_P_exists_ch_47c0d4289d50
import Theorems.hex_5b.hex_14.Thm_P2M_ChowFormHeightComparison__CF_P_exists_mem_fca16b19dbbd
import Theorems.hex_63.hex_c2.Thm_P2M_ChowFormHeightComparison__CF_P_isUnit_germ_8f3e6b33c28c
import Theorems.hex_9d.hex_8d.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_ptIdeal_eq_92d561661b6c
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_ProjSpace_IsCoordFamily_exists_mem
import Theorems.hex_3a.hex_71.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
theorem _root_.solution (hE : Emb p s) (j : Fin m) (z : Z) : z ∈ nonzeroLocus (s j) ↔ X j ∉ ptIdeal p s z := by
  obtain ⟨k, hz⟩ := exists_mem hE z
  obtain ⟨t, h⟩ := exists_ch hE k
  have hzc : z ∈ (⨆ i, B.U i) := by
    rw [hE.isLB.cover]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hzc
  rw [h.ptIdeal_eq hE.isLB hz, ChowFormHeightComparison₂.CF.A.mem_pr_homog (isHomogeneous_X R j), mem_qOf, not_not,
    eval₂Hom_X', isUnit_germ hi, h.germ hz hi j]
  exact IsUnit.mul_iff.trans (and_iff_left ((isUnit_germ hi).mp hz))
end ChowFormHeightComparison₂.CF.P
