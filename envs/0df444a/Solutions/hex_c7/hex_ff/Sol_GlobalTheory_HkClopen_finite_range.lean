-- Prove2me | solution 1 for GlobalTheory.HkClopen.finite_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:03:19.556264+00:00
-- url     : https://prove2.me/submissions/a2a005c2-33fa-4888-bbe5-6571ad28d2cf

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.HkClopen
variable {S : Scheme.{0}}
namespace GlobalTheory.HkClopen
theorem _root_.solution {O M : Type} [AddCommGroup O] [Module.Finite ℤ O] [CommGroup M] (f : O → M)
    (hf : ∀ a b, f (a + b) = f a * f b) {n : ℕ} (hn : 0 < n) (h : ∀ a, f a ^ n = 1) : (Set.range f).Finite := by
  let φ : Multiplicative O →* M := MonoidHom.mk' (fun x => f x.toAdd) fun x y => hf _ _
  have : AddGroup.FG O := Module.Finite.iff_addGroup_fg.1 inferInstance
  have : Group.FG φ.range := inferInstance
  have : Finite φ.range := CommGroup.finite_of_fg_torsion _ (by
    rintro ⟨_, a, rfl⟩
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subtype.ext (h _)⟩)
  exact Set.Finite.subset (Set.toFinite (φ.range : Set M)) (by rintro _ ⟨a, rfl⟩; exact ⟨Multiplicative.ofAdd a, rfl⟩)
end GlobalTheory.HkClopen
