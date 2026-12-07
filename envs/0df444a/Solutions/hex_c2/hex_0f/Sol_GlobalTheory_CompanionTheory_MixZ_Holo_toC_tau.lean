-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.Holo.toC_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:48.719211+00:00
-- url     : https://prove2.me/submissions/72f4ad1f-073b-4acc-a81f-22ada3ac78cf

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_2e.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicLiftGivesHolomorphicSection
import Theorems.hex_16.hex_f6.Thm_GlobalTheory_CompanionTheory_MixZ_Holo_pullRatio_comp_chartMap
import Theorems.hex_df.hex_81.Thm_GlobalTheory_CompanionTheory_MixZ_Holo_rho_coordVal
import Theorems.hex_b6.hex_01.Thm_GlobalTheory_CompanionTheory_MixZ_Holo_baseRingHom_toC
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_ProjSpace_pullRatio_of_eq
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_33.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_hom_ext
import Theorems.hex_ce.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_hom_ext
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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.Holo
variable {m : ℕ} {n : Fin (m + 1) → ℕ}
variable (c : ∀ k, Bk n k)
open GlobalTheory.QCoh.Qcqs
namespace GlobalTheory.CompanionTheory.MixZ.Holo
theorem _root_.solution : toC c ≫ tau c = (mchart c).ι := by
  refine GroundTheory.Arith.SchemeCoh.ProjSpace.hom_ext m n _ _ fun k => ?_
  have e : (toC c ≫ tau c) ≫ prB n k = toC c ≫ chartMap c k := by rw [Category.assoc, tau_pr]
  have h₀ : ⊤ ≤ (toC c ≫ chartMap c k) ⁻¹ᵁ chart ℤ (n k) (c k) :=
    le_trans le_top ((toC c).preimage_mono (chartMap_top c k))
  have h₂ : ⊤ ≤ ((mchart c).ι ≫ prB n k) ⁻¹ᵁ chart ℤ (n k) (c k) :=
    le_trans (mchart c).ι_preimage_self.ge ((mchart c).ι.preimage_mono (mchart_le c k))
  refine GlobalTheory.ProjSpace.hom_ext (specZIsTerminal.hom_ext _ _) fun _ => ⟨⊤, trivial, c k, e ▸ h₀, h₂, fun j => ?_⟩
  rw [pullRatio_of_eq e _ h₀, pullRatio_comp_chartMap, baseRingHom_toC]
  refine (congrArg ((mchart c).ι.appLE (mchart c) ⊤ (mchart c).ι_preimage_self.ge).hom (rho_coordVal c k j)).trans ?_
  exact appLE_pullRatio _ _
end GlobalTheory.CompanionTheory.MixZ.Holo
