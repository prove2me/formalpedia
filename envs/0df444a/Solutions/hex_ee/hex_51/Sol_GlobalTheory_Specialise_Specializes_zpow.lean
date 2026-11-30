-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:20:27.670964+00:00
-- url     : https://prove2.me/submissions/b88cc16d-fd22-41aa-819d-07c165451c4b

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv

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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
open MonObj
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {S : Scheme.{0}} {A : Over S}
  {hi : Function.Injective i} {ev : R →+* C} {b : Sp R ⟶ S} {sK : Sp K ⟶ S} {sC : Sp C ⟶ S}
namespace GlobalTheory.Specialise
namespace Specializes
theorem _root_.solution [GrpObj A] {x : Over.mk sK ⟶ A} {y : Over.mk sC ⟶ A}
    (h : Specializes hi ev A.hom b x.left y.left) (n : ℤ) : Specializes hi ev A.hom b (x ^ n).left (y ^ n).left := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa only [zpow_natCast] using h.pow n
  · simpa only [zpow_neg, zpow_natCast] using (h.pow n).inv
end Specializes
end GlobalTheory.Specialise
