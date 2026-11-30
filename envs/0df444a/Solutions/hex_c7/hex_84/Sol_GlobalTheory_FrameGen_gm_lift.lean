-- Prove2me | solution 1 for GlobalTheory.FrameGen.gm_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:10.744053+00:00
-- url     : https://prove2.me/submissions/0bfee2fa-7bcb-41b8-bfab-eea95bb2cc7d

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
namespace GlobalTheory.FrameGen
theorem _root_.solution {Y Y' : Scheme.{0}} {x : Y ⟶ Z} {V : Z.Opens} (y : Y ⟶ V.toScheme) (e : y ≫ V.ι = x) (r : Y' ⟶ Y) (z : Y')
    (a : Γ(Z, V)ˣ) (c : Γ(V.toScheme, ⊤)ˣ) (hc : V.topIso.inv.hom a.val = c.val) :
    gm (r ≫ x) z V a = gm (r ≫ y) z ⊤ c := by
  subst e
  apply Units.ext
  have hm : ∀ t : V.toScheme, V.ι t ∈ V := fun t => t.2
  have e : V.topIso.inv = V.ι.appLE V ⊤ (fun t _ => hm t) := (Scheme.Opens.ι_appLE V V ⊤ (fun t _ => hm t)).symm
  rw [← gs_unit _ z _ (hm _), ← Category.assoc, ← gs_pull _ V.ι z _ (hm _), ← gs_unit _ z ⊤ trivial, ← hc, e]
  exact (gs_res (r ≫ y) z (show ⊤ ≤ V.ι ⁻¹ᵁ V from fun t _ => hm t) trivial _).symm
end GlobalTheory.FrameGen
