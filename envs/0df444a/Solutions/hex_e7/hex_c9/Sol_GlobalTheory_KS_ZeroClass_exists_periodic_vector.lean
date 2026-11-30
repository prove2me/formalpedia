-- Prove2me | solution 1 for GlobalTheory.KS.ZeroClass.exists_periodic_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:34:13.408141+00:00
-- url     : https://prove2.me/submissions/4f6c0c7d-b6c7-4873-8c70-d8a6d25f7cf2

import Mathlib
import Definitions.hex_89.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSymm
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_48.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueUniformisingVectorVerticalTangentStatement
import Definitions.hex_51.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreCoords
import Definitions.hex_a1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDifferentiableOnVerticalVectorFieldStatement
import Definitions.hex_11.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalDerivationAlongFibreOfSmooth
import Definitions.hex_65.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldAbelianVarietyAlgebraic
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocDerRegularCoeff
import Definitions.hex_95.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AlgebraicCoboundaryOfHolomorphicCoboundary
import Definitions.hex_ca.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HolomorphicLiftRegularOfPeriodsZero
import Theorems.hex_41.hex_ac.Thm_GlobalTheory_KS_ZeroClass_ptOf_of_le
import Theorems.hex_b5.hex_28.Thm_GlobalTheory_KS_ZeroClass_ptDer_sub
import Theorems.hex_06.hex_92.Thm_GlobalTheory_KS_ZeroClass_ex_add_lattice
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_KS_VertReg_ptDer_ptOf
import Theorems.hex_fa.hex_9c.Thm_GlobalTheory_KS_VertReg_ptOf_const
import Theorems.hex_23.hex_ad.Thm_GlobalTheory_SectionTheta_ex_add_lattice
import Theorems.hex_01.hex_f9.Thm_GlobalTheory_T_existsUnique_uniformising_vector_vertical_tangent
import Theorems.hex_5c.hex_b8.Thm_GlobalTheory_T_exists_differentiableOn_verticalVectorField
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.ZeroClass
open VertReg
variable {P₀ : Out.PolAV (Sp ℂ)} {u : HolUnif P₀.A P₀.L P₀.g} {Hm : Matrix (Fin P₀.g) (Fin P₀.g) ℂ} {χ : u.Λ → ℂ}
  {R : Type} [CommRing R] {x₀ : R →+* ℂ} {X : Scheme.{0}} {p : X ⟶ Sp R} {m : P₀.A.left ⟶ X}
namespace GlobalTheory.KS.ZeroClass
theorem _root_.solution (hu : GoodU u Hm χ) (hp : Smooth p) (hm : IsPullback m P₀.A.hom p (spMap x₀))
    {D : R → ℂ} {s} (hs : KSRel u p m D 0 s) {V : X.Opens} {d} (hd : LocDer P₀.A.hom p m D V d) :
    ∃ w : (Fin P₀.g → ℂ) → (Fin P₀.g → ℂ), DifferentiableOn ℂ w (dom u m V) ∧
      (∀ (l : u.Λ), ∀ z ∈ dom u m V, w (z + l) = w z) ∧
      ∀ W, W ≤ V → ∀ f, ∀ z ∈ dom u m W,
        s z W f = valAt' (u.ex z).left (m ⁻¹ᵁ W) (d W f) + fderiv ℂ (fn u m W f) z (w z) := by
  have hq : ∀ z, (u.ex z).left ≫ P₀.A.hom = 𝟙 _ := fun z => by simp
  have hex : ∀ (l : u.Λ) z, u.ex (z + l) = u.ex z := fun l z => ex_add_lattice u z l
  have hdomV : IsOpen (dom u m V) := (u.hol (m ⁻¹ᵁ V) 0).1
  have hpt : ∀ z ∈ dom u m V, PtDer ((u.ex z).left ≫ m)
      (fun W f => s z W f - ptOf V d (u.ex z).left W f) ∧
      ∀ r, s z ⊤ (constFn p ⊤ r) - ptOf V d (u.ex z).left ⊤ (constFn p ⊤ r) = 0 := fun z hz =>
    ⟨ptDer_sub (hs.der z) (ptDer_ptOf hd (u.ex z).left hz), fun r => by
      rw [hs.base z r, ptOf_const hd (u.ex z).left (hq z) hz r, sub_self]⟩
  obtain ⟨w, hw, hrep⟩ := GlobalTheory.T.exists_differentiableOn_verticalVectorField P₀ u Hm χ hu R x₀ X p m hp hm P₀.g (dom u m V) id
    (fun z W f => s z W f - ptOf V d (u.ex z).left W f) hdomV differentiable_id hpt
    (fun W f => ((hs.hol W f).mono fun z hz => hz.2).sub
      (((u.hol (m ⁻¹ᵁ (W ⊓ V)) (d (W ⊓ V) (resG X inf_le_left f))).2).mono fun z hz a ha => ⟨hz.2 ha, hz.1 ha⟩))
  refine ⟨w, hw, fun l z hz => ?_, fun W hWV f z hz => ?_⟩
  · have hzl : z + l ∈ dom u m V := by
      show ⊤ ≤ ((u.ex (z + l)).left ≫ m) ⁻¹ᵁ V
      rw [hex]; exact hz
    have hfn : ∀ W (f : Γ(X, W)), fderiv ℂ (fn u m W f) (z + l) = fderiv ℂ (fn u m W f) z := by
      intro W f
      have e : (fun x => fn u m W f (x + l)) = fn u m W f := by
        funext x; simp only [fn, hex]
      rw [← fderiv_comp_add_right, e]
    refine ((GlobalTheory.T.existsUnique_uniformising_vector_vertical_tangent P₀ u Hm χ hu R x₀ X p m hp hm z _ (hpt z hz).1 (hpt z hz).2).unique
      (fun W f hzW => ?_) (fun W f hzW => ?_))
    · have hzlW : z + l ∈ dom u m W := by
        show ⊤ ≤ ((u.ex (z + l)).left ≫ m) ⁻¹ᵁ W
        rw [hex]; exact hzW
      have e := hrep (z + l) hzl W f hzlW
      simp only [id, hex, hfn] at e
      rw [← e, hs.per l W f z hzW, Matrix.zero_mulVec, map_zero, add_zero]
    · exact hrep z hz W f hzW
  · have e := hrep z (fun a ha => hWV (hz ha)) W f hz
    rw [ptOf_of_le hd (u.ex z).left hWV hz f] at e
    simp only [id] at e
    rw [← e]; ring
end GlobalTheory.KS.ZeroClass
