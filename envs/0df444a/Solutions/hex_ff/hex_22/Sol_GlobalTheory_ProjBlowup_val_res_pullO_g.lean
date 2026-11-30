-- Prove2me | solution 1 for GlobalTheory.ProjBlowup.val_res_pullO_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:02.618373+00:00
-- url     : https://prove2.me/submissions/957c16fd-7cd6-42b7-829a-1c841bf58dcf

import Mathlib
import Definitions.hex_db.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionsGenerateIdealProjective
import Definitions.hex_db.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLineBundleSectionsGenerateIdealSheaf
import Theorems.hex_96.hex_ca.Thm_GlobalTheory_ProjSpace_resG_pullRatio
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjBlowup
variable {R : Type} [CommRing R] {N : ℕ} {X : Scheme.{0}}
namespace GlobalTheory.ProjBlowup
theorem _root_.solution (φ : X ⟶ PSpace R N) (e : ℕ) (i j : (pullO φ e).ι)
    {V : X.Opens} (h : V ≤ (pullO φ e).U i ⊓ (pullO φ e).U j) :
    ((res h ((pullO φ e).g i j) : Γ(X, V)ˣ) : Γ(X, V)) = pullRatio φ V i (h.trans inf_le_left) j ^ e := by
  have : (((pullO φ e).g i j : Γ(X, (pullO φ e).U i ⊓ (pullO φ e).U j)ˣ) :
      Γ(X, (pullO φ e).U i ⊓ (pullO φ e).U j)) = pullRatio φ _ i inf_le_left j ^ e :=
    Units.val_pow_eq_pow_val _ _
  rw [res, Units.coe_map, MonoidHom.coe_coe, this]
  exact (map_pow _ _ e).trans (congrArg (· ^ e) (resG_pullRatio h))
end GlobalTheory.ProjBlowup
