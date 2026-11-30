-- Prove2me | solution 1 for GlobalTheory.HomDescent.pol_countable_and_tangent_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:50:11.151802+00:00
-- url     : https://prove2.me/submissions/d53101fb-ea8b-4057-9944-17afe2ecf9cd

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_a8.hex_b5.Thm_GlobalTheory_HomLinear_exists_linear_of_isMonHom
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
namespace GlobalTheory.HomDescent
theorem _root_.solution (hT : ThetaUnifAV) (Q Q' : Out.PolAV (Sp ℂ)) :
    {f : Q.A ⟶ Q'.A | IsMonHom f}.Countable ∧
      ∀ f f' : Q.A ⟶ Q'.A, IsMonHom f → IsMonHom f' → (∀ v, IsTangent v → v ≫ f = v ≫ f') → f = f' := by
  obtain ⟨rig, hrig⟩ := Q.rigid
  obtain ⟨rig', hrig'⟩ := Q'.rigid
  obtain ⟨u, -, -, -, -, -, -, h2, -⟩ := hT Q rig hrig
  obtain ⟨u', -, -, -, -, -, h1', h2', -⟩ := hT Q' rig' hrig'
  have key := GlobalTheory.HomLinear.exists_linear_of_isMonHom Q.A Q'.A Q.isAb Q'.isAb Q.L Q'.L Q.g Q'.g u u' h1' h2'
  constructor
  · choose F hF hΛ hd hu using key
    have := u.discrete
    have := u'.discrete
    have : Countable u'.Λ := Finsupp.Countable.of_moduleFinite (R := ℤ)
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := u.Λ)
    rw [← Set.countable_coe_iff]
    refine Function.Injective.countable
      (f := fun (f : {f : Q.A ⟶ Q'.A | IsMonHom f}) (i : Fin n) =>
        (⟨F f.1 f.2 (s i), hΛ f.1 f.2 _ (s i).2⟩ : u'.Λ)) ?_
    intro f f' h
    have e1 : ∀ l : u.Λ, F f.1 f.2 l = F f'.1 f'.2 l := by
      intro l
      have hl : l ∈ Submodule.span ℤ (Set.range s) := hs ▸ Submodule.mem_top
      induction hl using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact congrArg Subtype.val (congrFun h i)
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => rw [Submodule.coe_smul, map_zsmul, map_zsmul, hx]
    have e2 : ∀ z, F f.1 f.2 z = F f'.1 f'.2 z := by
      intro z
      have hz : z ∈ Submodule.span ℝ (u.Λ : Set (Fin Q.g → ℂ)) := u.full ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem x hx => exact e1 ⟨x, hx⟩
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    exact Subtype.ext (hu f'.1 f'.2 f.1 fun z => by rw [← e2, hF])
  · intro f f' hf hf' h
    obtain ⟨F, hF, -, hd, -⟩ := key f hf
    obtain ⟨F', -, -, hd', hu'⟩ := key f' hf'
    refine hu' f fun z => ?_
    obtain ⟨v, ⟨hv, hvz⟩, -⟩ := h2 z
    have a := hd z v hv hvz
    have b := hd' z v hv hvz
    rw [← h v hv] at b
    rw [← hF, (h1' _ a.1).unique a.2 b.2]
end GlobalTheory.HomDescent
