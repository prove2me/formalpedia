-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPDict.TwLine.frameLaw_uOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:37.302363+00:00
-- url     : https://prove2.me/submissions/74c8a1b3-2f56-445b-932b-cff7aafb9ce2

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_09.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTwistedBundleExists
import Theorems.hex_8f.hex_a0.Thm_GlobalTheory_CompanionTheory_MPDict_TwLine_iso_law
import Theorems.hex_0f.hex_b3.Thm_GlobalTheory_CompanionTheory_MPDict_TwLine_res_twB_g
import Theorems.hex_bc.hex_d5.Thm_GlobalTheory_CompanionTheory_MPDict_TwLine_blockUnit_self
import Theorems.hex_96.hex_dc.Thm_GlobalTheory_CompanionTheory_MPDict_TwLine_res_uOf
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.TwLine
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
variable {M : HermLB (mpStr ℤ m n)} {b : Fin m} {t : ℤ}
namespace GlobalTheory.CompanionTheory.MPDict.TwLine
theorem _root_.solution {w : LB.Iso M.B (twB m n b t)} (hw : w.IsGen) : FrameLaw M (uOf w) := by
  intro i j c
  have hc : M.B.U i ⊓ M.B.U j ⊓ mchart c ≤ mchart c ⊓ mchart c := le_inf inf_le_right inf_le_right
  have hU := (inf_le_right : M.B.U i ⊓ M.B.U j ⊓ mchart c ≤ mchart c).trans (mchart_le_U b t c)
  have hi : M.B.U i ⊓ M.B.U j ⊓ mchart c ≤ (twB m n b t).U (twIdx b t c) ⊓ M.B.U i :=
    le_inf hU (inf_le_left.trans inf_le_left)
  have hj : M.B.U i ⊓ M.B.U j ⊓ mchart c ≤ (twB m n b t).U (twIdx b t c) ⊓ M.B.U j :=
    le_inf hU (inf_le_left.trans inf_le_right)
  have e := iso_law hw (twIdx b t c, i) (twIdx b t c, j) hi hj (le_inf hU hU) inf_le_left
  rw [res_twB_g b t c c hc, blockUnit_self, blockUnit_self, one_zpow, one_mul, one_mul] at e
  rw [res_uOf w j c _ hj, res_uOf w i c _ hi]
  exact (eq_inv_mul_iff_mul_eq.1 e).symm
end GlobalTheory.CompanionTheory.MPDict.TwLine
