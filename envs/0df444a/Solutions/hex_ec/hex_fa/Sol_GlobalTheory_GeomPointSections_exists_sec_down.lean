-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_sec_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:14:39.02107+00:00
-- url     : https://prove2.me/submissions/ca4c3538-d07a-4064-bee9-73e3132d920b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_ca.hex_b0.Thm_GlobalTheory_GeomPointSections_exists_sec_transfer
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
    {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} (h : Y' ⟶ Y) (hh : ∀ i, φ' i ≫ F = h ≫ φ i)
    (s : LB.Sec (LB.LinComb L φ ε)) : ∃ s' : LB.Sec (LB.LinComb L' φ' ε),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) p q, h (r z) ∈ LB.wchart L φ p → r z ∈ LB.wchart L' φ' q →
        gs (r ≫ h) z (LB.wchart L φ p) (s.f p) =
          (pw w φ' ε r z p q).val * gs r z (LB.wchart L' φ' q) (s'.f q) := by
  have e : (fun i => φ' i ≫ F) = fun i => h ≫ φ i := funext hh
  have m : ∀ (y : Y') p, h y ∈ LB.wchart L φ p → y ∈ LB.wchart L (fun i => φ' i ≫ F) p := fun y p hy => by
    rw [e]; exact (mem_wchart_comp φ h y p).2 hy
  obtain ⟨s', hs'⟩ := exists_sec_transfer (DVR.linComb_isLB L' hL' φ' ε) (DVR.linComb_isLB L hL φ ε) h
    (fun Z r z q p => (pw w φ' ε r z p q)⁻¹) (fun q p => by
      obtain ⟨u, hu⟩ := exists_pw w φ' ε p q
      have le : LB.wchart L' φ' q ⊓ h ⁻¹ᵁ LB.wchart L φ p ≤
          LB.wchart L (fun i => φ' i ≫ F) p ⊓ LB.wchart L' φ' q := fun y hy => ⟨m y p hy.2, hy.1⟩
      exact ⟨(res le u)⁻¹, fun Z r z h₁ h₂ => (map_inv _ _).trans (congrArg (·⁻¹)
        ((gm_res r z le ⟨h₁, h₂⟩ u).trans (hu Z r z (le ⟨h₁, h₂⟩))))⟩)
    (fun y (q q' : K → L'.ι) (p p' : K → L.ι) a b c d => by
      have e₁ := pw_trans hw φ' ε (𝟙 Y') y (m y p c) (m y p' d) a b
      rw [e, trF_comp φ] at e₁
      refine (congrArg (·⁻¹) e₁).trans (Eq.trans ?_ (congrArg₂ (· * ·) (congrArg₂ (fun a b => a * b⁻¹)
        (gm_linComb L' φ' ε (𝟙 Y') y q q' a b).symm (gm_linComb L φ ε (𝟙 Y' ≫ h) y p p' c d).symm) rfl))
      show (_ * _⁻¹ * _)⁻¹ = trF φ' ε (𝟙 Y') y q q' * (trF φ ε (𝟙 Y' ≫ h) y p p')⁻¹ * _
      rw [mul_inv, mul_inv, inv_inv, mul_comm (trF φ ε (𝟙 Y' ≫ h) y p p')⁻¹]) s
  refine ⟨s', fun Z r z p q h₁ h₂ => ?_⟩
  exact (Units.mul_inv_cancel_left _ _).symm.trans (congrArg _ (hs' Z r z q p h₂ h₁).symm)
end GlobalTheory.GeomPointSections
