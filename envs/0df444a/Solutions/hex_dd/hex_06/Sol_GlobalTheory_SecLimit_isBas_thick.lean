-- Prove2me | solution 1 for GlobalTheory.SecLimit.isBas_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:13:15.302217+00:00
-- url     : https://prove2.me/submissions/a7a7db68-8df7-43f6-b757-9c86cb20abad

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueLimit
import Definitions.hex_e1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTwistedSectionOfCompatibleLevels
import Theorems.hex_c6.hex_44.Thm_GlobalTheory_SecLimit_isPullback_snd
import Theorems.hex_b3.hex_63.Thm_GlobalTheory_SecLimit_exists_isBas
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_SecLimit_exists_lift
import Theorems.hex_14.hex_ae.Thm_GlobalTheory_SecLimit_IsBas_reduce
import Theorems.hex_a6.hex_53.Thm_GlobalTheory_SecLimit_pull_cst
import Theorems.hex_cc.hex_50.Thm_GlobalTheory_SecLimit_pull_mem
import Theorems.hex_01.hex_bb.Thm_GlobalTheory_SecLimit_pull_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.SecLimit
variable {V : Type} [CommRing V] [IsDomain V] (D : DegPre V) (k : ℕ) (α : D.X)
variable {D k α}
variable [IsLocalRing V]
namespace GlobalTheory.SecLimit
theorem _root_.solution (hT : SecTwistSt) (hk : 1 ≤ k) {b : Fin (k ^ D.P.g) → Vals D.P.L D.P.A.left}
    (hb : IsBas (cst D.P.L D.P.A.hom) (famVals D k α (𝟙 _)) b) (e : ℕ) :
    IsBas (cst D.P.L (pullback.snd D.P.A.hom (thick V (IsLocalRing.maximalIdeal V) e)))
      (famVals D k α (pullback.fst D.P.A.hom (thick V (IsLocalRing.maximalIdeal V) e)))
      (fun i => pull D.P.L (pullback.fst D.P.A.hom (thick V (IsLocalRing.maximalIdeal V) e)) (b i)) := by
  have : Nontrivial (V ⧸ IsLocalRing.maximalIdeal V ^ (e + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal V).ne_top
      (Ideal.pow_le_self (Nat.succ_ne_zero e)))
  have : IsLocalRing (V ⧸ IsLocalRing.maximalIdeal V ^ (e + 1)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let g' : V ⧸ IsLocalRing.maximalIdeal V ^ (e + 1) →+* IsLocalRing.ResidueField V :=
    Ideal.Quotient.lift _ (IsLocalRing.residue V) (fun a ha => (IsLocalRing.residue_eq_zero_iff a).2
      (Ideal.pow_le_self (Nat.succ_ne_zero e) ha))
  have hg' : ∀ v, g' (Ideal.Quotient.mk _ v) = IsLocalRing.residue V v := fun v => rfl
  have : IsLocalHom g' := ⟨fun a ha => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hg'] at ha
    exact (isUnit_of_map_unit (IsLocalRing.residue V) v ha).map _⟩
  have hm : (snd (resPt V) D.P.A).left ≫ D.P.A.hom =
      ((fst (resPt V) D.P.A).left ≫ Spec.map (CommRingCat.ofHom g')) ≫ thick V (IsLocalRing.maximalIdeal V) e := by
    rw [Over.w (snd (resPt V) D.P.A)]
    change pullback.fst _ _ ≫ (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V)) ≫ 𝟙 _) =
      (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom g')) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))
    rw [Category.comp_id, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let m := pullback.lift (snd (resPt V) D.P.A).left ((fst (resPt V) D.P.A).left ≫ Spec.map (CommRingCat.ofHom g')) hm
  obtain ⟨b', hb'⟩ := exists_isBas (α := α) hT hk
    (IsPullback.of_hasPullback D.P.A.hom (thick V (IsLocalRing.maximalIdeal V) e))
  obtain ⟨b'', hb''⟩ := exists_isBas (α := α) hT hk (isPullback_snd (D := D) (resPt V))
  refine IsBas.reduce (ρ' := pull D.P.L m) (g' := g') (fun a => pull_cst _ pullback.condition a)
    (fun a => pull_cst g' (pullback.lift_snd _ _ _) a) ?_ ?_ ?_ hb hb' hb''
  · intro s hs
    exact pull_mem hs _ (fun i => by simp)
  · intro s hs
    exact pull_mem hs m (fun i => (pullback.lift_fst_assoc _ _ _ _).symm)
  · intro s hs
    obtain ⟨s0, hs0, rfl⟩ := exists_lift hT hk s hs
    exact ⟨s0, hs0, by rw [pull_pull]; exact congrArg (fun x => pull D.P.L x s0) (pullback.lift_fst _ _ _).symm⟩
end GlobalTheory.SecLimit
