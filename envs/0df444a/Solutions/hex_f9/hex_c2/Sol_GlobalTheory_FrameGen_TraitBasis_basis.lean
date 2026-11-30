-- Prove2me | solution 1 for GlobalTheory.FrameGen.TraitBasis.basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:52:57.937183+00:00
-- url     : https://prove2.me/submissions/834fff96-f6a1-4595-9dbe-4bdd7b840e2c

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_34.hex_86.Thm_GlobalTheory_FrameGen_hom_unique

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
variable {U : Z.Opens} {m n : ℕ} {b : Fin m → LB.Sec (LPow G L (N : ℤ) (Over.mk U.ι))}
namespace GlobalTheory.FrameGen
namespace TraitBasis
theorem _root_.solution (hb : TraitBasis G L N U b) {W : Type} [CommRing W] [IsDomain W] [IsLocalRing W] (hW : CDvr W)
    {χ : Sp W ⟶ Z} (y : Over.mk χ ⟶ Over.mk U.ι) (hr : Set.range (jK W ≫ χ) ⊆ abLocus G) : BasisAlong G L N y b := by
  obtain ⟨χ₀, e⟩ : ∃ χ₀ : Sp W ⟶ U.toScheme, χ₀ ≫ U.ι = χ := ⟨y.left, Over.w y⟩
  subst e
  rw [hom_unique y (Over.homMk χ₀ rfl)]
  exact hb W hW χ₀ hr
end TraitBasis
end GlobalTheory.FrameGen
