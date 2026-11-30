-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.val_powGenT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:44:05.344156+00:00
-- url     : https://prove2.me/submissions/6b57f5a3-e5bb-4d12-b273-c5bca3a98e54

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {L : LB A.left} {k : ℤ}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {T : Over S} (θ : ThetaGrp A L k T) (n : ℕ) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z)
    {J : (Z ⟶ A.left) → L.ι} (hJ : Good L z J) :
    val (powGen A L k θ n) r z J = ∏ j₀ : Fin n, val θ.φ (r ≫ (translT A (θ.pt ^ (j₀ : ℕ))).left) z J := by
  have e : ∀ j₀ : Fin n, val (LB.pullGen L _ _ θ.φ (translT A (θ.pt ^ (j₀ : ℕ))).left) r z J =
      val θ.φ (r ≫ (translT A (θ.pt ^ (j₀ : ℕ))).left) z J := fun j₀ => val_pull hJ _ _ _
  simp only [← e]
  simp only [val, powGen]
  exact (map_prod _ _ _).trans (Finset.prod_congr rfl fun j₀ _ => gm_res r z _ (hJ.mem (powφ A θ.pt n) r) _)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
