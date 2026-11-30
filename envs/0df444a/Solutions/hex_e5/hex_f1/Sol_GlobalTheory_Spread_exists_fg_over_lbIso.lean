-- Prove2me | solution 1 for GlobalTheory.Spread.exists_fg_over_lbIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:28:32.65935+00:00
-- url     : https://prove2.me/submissions/bbe737a0-37b6-4bee-97d8-ed692b81f107

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
import Theorems.hex_1f.hex_78.Thm_GlobalTheory_Spread_lbIso_pull_pull
import Theorems.hex_e4.hex_5b.Thm_GlobalTheory_Spread_exists_fg_forall_comp_eq
import Theorems.hex_f0.hex_d5.Thm_GlobalTheory_Spread_hom_ext_bcMap
import Theorems.hex_f1.hex_b6.Thm_GlobalTheory_exists_fg_lbIso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.Spread
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {B Z S : Scheme.{0}} (pB : B ⟶ Sp k) [QuasiCompact pB]
  [QuasiSeparated pB] (q : Z ⟶ S) [LocallyOfFinitePresentation q]
namespace GlobalTheory.Spread
theorem _root_.solution {R₁ : Subalgebra k A} (h₁ : R₁.FG) (y : Sp R₁ ⟶ S)
    (Φ : pullback pB (spMap (algebraMap k A)) ⟶ Z) (hΦ : Φ ≫ q = pullback.snd _ _ ≫ spMap R₁.val.toRingHom ≫ y)
    {L : LB Z} {M : LB B} (hL : L.IsLB) (hM : M.IsLB) (H : LBIso (L.pull Φ) (M.pull (pullback.fst _ _))) :
    ∃ (R : Subalgebra k A) (h : R₁ ≤ R) (ψ : pullback pB (spMap (algebraMap k R)) ⟶ Z), R.FG ∧
      ψ ≫ q = pullback.snd _ _ ≫ spMap (Subalgebra.inclusion h).toRingHom ≫ y ∧ bcMap pB R.val ≫ ψ = Φ ∧
      LBIso (L.pull ψ) (M.pull (pullback.fst _ _)) := by
  have : Algebra.FiniteType k R₁ := (Subalgebra.fg_iff_finiteType _).1 h₁
  have : LocallyOfFinitePresentation (spMap (algebraMap k R₁)) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 this))
  let Φ₁ : pullback pB (spMap (algebraMap k A)) ⟶ pullback q y :=
    pullback.lift Φ (pullback.snd _ _ ≫ spMap R₁.val.toRingHom) (by rw [hΦ, Category.assoc])
  obtain ⟨R₂, ψ, h₂, le, hψ⟩ := exists_fg_forall_comp_eq pB (pullback.snd q y ≫ spMap (algebraMap k R₁))
    (fun _ : Unit => Φ₁) (fun _ => by
      rw [pullback.lift_snd_assoc, Category.assoc, spMap_algHom_comp, pullback.condition]) R₁ h₁
  obtain ⟨e₁, e₂⟩ := hψ ()
  have e₃ : ψ () ≫ pullback.snd q y = pullback.snd _ _ ≫ spMap (Subalgebra.inclusion le).toRingHom := by
    refine hom_ext_bcMap pB R₂.val Subtype.val_injective (spMap (algebraMap k R₁)) ?_ ?_
    · rw [Category.assoc, e₁, Category.assoc, spMap_algHom_comp, pullback.condition]
    · rw [← Category.assoc, e₂, pullback.lift_snd, bcMap_snd_assoc, spMap_comp_ring]
      rfl
  have e₄ : Φ = bcMap pB R₂.val ≫ ψ () ≫ pullback.fst q y := by rw [← Category.assoc, e₂, pullback.lift_fst]
  obtain ⟨R, le', hR, hI⟩ := exists_fg_lbIso pB h₂ (L.pull (ψ () ≫ pullback.fst q y)) (M.pull (pullback.fst _ _))
    (pull_isLB hL _) (pull_isLB hM _)
    (LBIso.trans (pull_isLB (pull_isLB hL _) _) (pull_isLB hL _) (pull_isLB (pull_isLB hM _) _)
      (lbIso_pull_pull hL _ e₄).symm (LBIso.trans (pull_isLB hL _) (pull_isLB hM _) (pull_isLB (pull_isLB hM _) _) H
        (lbIso_pull_pull hM _ (bcMap_fst pB R₂.val).symm)))
  refine ⟨R, le.trans le', bcMap pB (Subalgebra.inclusion le') ≫ ψ () ≫ pullback.fst q y, hR, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% e₃, bcMap_snd_assoc, ← Category.assoc (spMap _),
      spMap_comp_ring]
    rfl
  · rw [e₄, bcMap_comp_of_eq_assoc pB _ _ R₂.val fun _ => rfl]
  · exact LBIso.trans (pull_isLB hL _) (pull_isLB (pull_isLB hL _) _) (pull_isLB hM _) (lbIso_pull_pull hL _ rfl)
      (LBIso.trans (pull_isLB (pull_isLB hL _) _) (pull_isLB (pull_isLB hM _) _) (pull_isLB hM _) hI
        (lbIso_pull_pull hM _ (bcMap_fst pB (Subalgebra.inclusion le')).symm).symm)
end GlobalTheory.Spread
