-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.baseChangeIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:36:16.995907+00:00
-- url     : https://prove2.me/submissions/55af3ed7-fbdc-49b1-9079-c21534160772

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_b0.hex_07.Thm_GlobalTheory_PDivGroup_TorsionTower_semiOf_semiOf
import Theorems.hex_36.hex_00.Thm_GlobalTheory_PDivGroup_TorsionTower_toBase_y
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent OAct IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open ReciprocityTheory.ChartRestriction.G.Semi (Gm)
open GlobalTheory.DeRham (spOver spOver_comp GrpMor)
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.TorsionTower
variable {G H K : PDivGroup p O} {A A₁ A₂ : Over (Sp O)} [GrpObj A] [GrpObj A₁] [GrpObj A₂]
variable [Algebra O O'] {A' : Over (Sp O')} [GrpObj A'] {φ : A'.left ⟶ A.left}
  (t : G.TorsionTower A) (h : IsGrpPullback A' A (spMap (algebraMap O O')) φ)
namespace GlobalTheory.PDivGroup.TorsionTower
theorem _root_.solution {G' : PDivGroup p O'} (t' : G'.TorsionTower A') :
    (t.baseChangeIso h t').hom = (t'.semiHom t (grpMor_of_isGrpPullback h)).lift := by
  refine baseChange_hom_ext fun n a => ?_
  rw [SemiHom.lift_app, one_smul]
  have h1 : ∀ n, spMap ((SemiHom.ofHom (t.baseChangeIso h t').hom).app n).toRingHom ≫
      ((t.baseChange h).y n).left = (t'.y n).left ≫ 𝟙 _ := fun n =>
    congrArg Over.Hom.left (t'.map_y (t.baseChange h) (𝟙 A') n)
  have h2 : ∀ n, spMap ((t'.semiHom t (grpMor_of_isGrpPullback h)).app n).toRingHom ≫
      (t.y n).left = (t'.y n).left ≫ 𝟙 _ ≫ φ := fun n => by
    rw [Category.id_comp]; exact t'.semiOf_y t _ n
  exact ((t.baseChange h).semiOf_semiOf t t' (t.toBase_y h) h1 h2 n a).symm
end GlobalTheory.PDivGroup.TorsionTower
