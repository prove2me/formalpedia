-- Prove2me | solution 1 for GlobalTheory.PolIsoDescent.exists_torsion_of_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:11.517301+00:00
-- url     : https://prove2.me/submissions/66343b05-d906-4c6e-bcec-5f23dd42b5e8

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_37.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfSmoothOfGeometricPoints
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_1f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigidifiedFaithfullyFlatDescent
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Theorems.hex_11.hex_25.Thm_GlobalTheory_PolIsoDescent_flat_surjective
import Theorems.hex_42.hex_4f.Thm_GlobalTheory_PolIsoDescent_charZero_of_hom
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.PolIsoDescent
open GlobalTheory.GenSpread
namespace GlobalTheory.PolIsoDescent
theorem _root_.solution (hM : MulNSt) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) {F C : Type}
    [Field F] [IsAlgClosed F] [Field C] [IsAlgClosed C] [CharZero C] (i : Sp F ⟶ Sp C) (t : Sp C ⟶ S) {n : ℕ}
    (hn : 1 ≤ n) (x : Over.mk (i ≫ t) ⟶ P.A) (hx : x ^ n = 1) :
    ∃ z : Over.mk t ⟶ P.A, z ^ n = 1 ∧ x.left = i ≫ z.left := by
  have := charZero_of_hom i
  obtain ⟨_, _⟩ := flat_surjective i
  have : Epi i := Flat.epi_of_flat_of_surjective _
  have h := (hM S P n hn).2.2.2.2
  have h₁ := h F (i ≫ t) (Nat.cast_ne_zero.2 (by omega))
  have h₂ := h C t (Nat.cast_ne_zero.2 (by omega))
  let ρ : Over.mk (i ≫ t) ⟶ Over.mk t := Over.homMk i rfl
  let r : {x : Over.mk t ⟶ P.A // x ^ n = 1} → {x : Over.mk (i ≫ t) ⟶ P.A // x ^ n = 1} := fun z =>
    ⟨ρ ≫ z.1, by rw [← MonObj.comp_pow, z.2, MonObj.comp_one]⟩
  have hr : Function.Injective r := fun a b e => Subtype.ext (Over.OverMorphism.ext
    ((cancel_epi i).1 (congrArg (fun q => q.1.left) e)))
  have : Finite {x : Over.mk (i ≫ t) ⟶ P.A // x ^ n = 1} :=
    Nat.finite_of_card_ne_zero (by rw [h₁]; positivity)
  obtain ⟨z, hz⟩ := ((Nat.bijective_iff_injective_and_card r).2 ⟨hr, h₂.trans h₁.symm⟩).2 ⟨x, hx⟩
  exact ⟨z.1, z.2, (congrArg (fun q => q.1.left) hz).symm⟩
end GlobalTheory.PolIsoDescent
