-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_sec_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:04:05.371198+00:00
-- url     : https://prove2.me/submissions/eda4fb48-40e4-4ca5-b96c-06a544dd70ea

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_ca.hex_b0.Thm_GlobalTheory_GeomPointSections_exists_sec_transfer
import Theorems.hex_27.hex_72.Thm_GlobalTheory_GeomPointSections_pw_comp
import Theorems.hex_fd.hex_fb.Thm_GlobalTheory_GeomPointSections_trF_comp
import Theorems.hex_89.hex_c9.Thm_GlobalTheory_GeomPointSections_mem_wchart_comp
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_db.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_pw
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_ef.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pw_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {X X' Y Y' : Scheme.{0}}
variable {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
namespace GlobalTheory.GeomPointSections
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB)
    {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} (k : Y ⟶ Y') (hk : ∀ i, φ i = (k ≫ φ' i) ≫ F)
    (s' : LB.Sec (LB.LinComb L' φ' ε)) : ∃ s : LB.Sec (LB.LinComb L φ ε),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p q, r z ∈ LB.wchart L φ p → k (r z) ∈ LB.wchart L' φ' q →
        gs r z (LB.wchart L φ p) (s.f p) =
          (pw w φ' ε (r ≫ k) z p q).val * gs (r ≫ k) z (LB.wchart L' φ' q) (s'.f q) := by
  obtain rfl : φ = fun i => (k ≫ φ' i) ≫ F := funext hk
  refine exists_sec_transfer (DVR.linComb_isLB L hL _ ε) (DVR.linComb_isLB L' hL' φ' ε) k
    (fun Z r z p q => pw w φ' ε (r ≫ k) z p q) (fun p q => ?_) (fun y (p p' : K → L.ι) (q q' : K → L'.ι) a b c d => ?_) s'
  · obtain ⟨u, hu⟩ := exists_pw w (fun i => k ≫ φ' i) ε p q
    have le : LB.wchart L (fun i => (k ≫ φ' i) ≫ F) p ⊓ k ⁻¹ᵁ LB.wchart L' φ' q ≤
        LB.wchart L (fun i => (k ≫ φ' i) ≫ F) p ⊓ LB.wchart L' (fun i => k ≫ φ' i) q :=
      fun y hy => ⟨hy.1, (mem_wchart_comp φ' k y q).2 hy.2⟩
    exact ⟨res le u, fun Z r z h₁ h₂ => (gm_res r z le ⟨h₁, h₂⟩ u).trans
      ((hu Z r z (le ⟨h₁, h₂⟩)).trans (pw_comp w φ' ε k r z p q))⟩
  · have e := pw_trans hw (fun i => k ≫ φ' i) ε (𝟙 Y) y a b ((mem_wchart_comp φ' k y q).2 c)
      ((mem_wchart_comp φ' k y q').2 d)
    rw [pw_comp, pw_comp, trF_comp φ'] at e
    exact e.trans (congrArg₂ (· * ·) (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb L _ ε (𝟙 Y) y p p' a b).symm
      (gm_linComb L' φ' ε (𝟙 Y ≫ k) y q q' c d).symm) rfl)
end GlobalTheory.GeomPointSections
