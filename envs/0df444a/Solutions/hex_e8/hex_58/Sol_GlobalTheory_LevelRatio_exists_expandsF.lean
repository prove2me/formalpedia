-- Prove2me | solution 1 for GlobalTheory.LevelRatio.exists_expandsF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:25.441514+00:00
-- url     : https://prove2.me/submissions/3de05a13-319c-4e63-8536-d89f18848db3

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueOfIsAdicComplete
import Definitions.hex_9e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPtsEquiv
import Theorems.hex_90.hex_95.Thm_GlobalTheory_LevelRatio_expandsG_smul
import Theorems.hex_7d.hex_6f.Thm_GlobalTheory_ConstFam_toStk_eq
import Theorems.hex_ba.hex_5f.Thm_GlobalTheory_FieldBaseChange_isoRelM_bijective
import Theorems.hex_ea.hex_3b.Thm_GlobalTheory_FieldBaseChange_isoRelM_iff
import Theorems.hex_09.hex_6f.Thm_GlobalTheory_FormalValue_toStkA_valR_eq_gs
import Theorems.hex_75.hex_0d.Thm_GlobalTheory_FormalValue_top_le_secChart
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_56.hex_20.Thm_GlobalTheory_ThetaScalar_toStk_valF_gs
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LevelRatio
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G) (F : Type) [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.LevelRatio
theorem _root_.solution (w : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK R))))
    (hw : w.IsGen) : ∃ nu : (TFK (R := R) F ⟶ A.A) → A.L.ι → U.LG.L.ι → F,
      ∀ (σ : H0 U.LG.L k) (f : ∀ x, SecBMod D.toPre k x) (s : Fam D.toPre F k) (e : F),
        (∀ n, U.ExpandsAt n k σ f) → (∀ x, famComp D.toPre F k x s = e • resF D.toPre F k x (f x)) →
        ∃ t, U.ExpandsF F k w t s ∧ ∀ (z : TFK (R := R) F ⟶ A.A) (zG : Sp F ⟶ G.left) (i : A.L.ι) (j : U.LG.L.ι),
          z.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) = zG → ⊤ ≤ z.left ⁻¹ᵁ A.L.U i →
          ⊤ ≤ zG ⁻¹ᵁ U.LG.L.U j → e * FormalValue.secVal (S := F) U σ zG j =
            nu z i j * valF (F := F) (ptSecT A.A z).left _ (t.f (fun _ => i)) := by
  let y : Sp F := IsLocalRing.closedPoint F
  refine ⟨fun z i j => valF (F := F) (z ≫ U.gen.inv).left ((U.LG.L.pull (pullback.fst G.hom (jK R))).U (fun _ => j) ⊓
    (A.L.pull U.gen.hom.left).U (fun _ => i)) (w.s (fun _ => j, fun _ => i)).val ^ k, fun σ f s e h hs => ?_⟩
  let n : TFK (R := R) F ⊗ A.A ⟶ UnifPre.GF (G := G) F := lift (fst _ _) (snd _ _ ≫ U.gen.inv)
  have hn : n ≫ U.genF F = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [n]
  have hn' : U.genF F ≫ n = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [n]
  obtain ⟨t, ht⟩ := ((isoRelM_bijective (k := k) (m := (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left)
    (g₁ := (snd (TFK (R := R) F) A.A).left) (h₁ := (U.genF F).left) A.isLB U.LG.isLB hw
    (congrArg (fun q => q.left) (lift_snd _ _ : U.genF F ≫ snd _ _ = _)) n.left
    (congrArg (fun q => q.left) hn) (congrArg (fun q => q.left) hn')).2
      (e • extendSec U F k (genericSec U k σ) : GroupSec U F k)).exists
  refine ⟨t, ⟨_, ht, expandsG_smul U F h hs⟩, ?_⟩
  rintro z _ i j rfl hi hj
  let r : TFK (R := R) F ⟶ UnifPre.GF (G := G) F := lift (𝟙 _) (z ≫ U.gen.inv)
  have r₁ : r.left ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left = (z ≫ U.gen.inv).left :=
    congrArg (fun q => q.left) (lift_snd _ _ : r ≫ snd _ _ = _)
  have r₂ : r.left ≫ (U.genF F).left = (ptSecT A.A z).left := by
    refine congrArg (fun q => q.left) (?_ : r ≫ U.genF F = ptSecT A.A z)
    apply CartesianMonoidalCategory.hom_ext <;> simp [r, ptSecT]
  have r₃ : r.left ≫ groupBase G F = 𝟙 _ := congrArg (fun q => q.left) (lift_fst _ _ : r ≫ fst _ _ = _)
  have r₄ : r.left ≫ UnifPre.gFK (G := G) F = z.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK R) := by
    rw [← Category.assoc, r₁, Over.comp_left, Category.assoc]
  have r₅ : r.left ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ U.gen.hom.left = z.left := by
    rw [← Category.assoc, r₁, ← Over.comp_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have a₂ : (r.left ≫ UnifPre.gFK (G := G) F) y ∈ U.LG.L.U j := r₄.symm ▸ hj trivial
  have a₁ : (r.left ≫ (snd (TFK (R := R) F) ((Over.pullback (jK R)).obj G)).left ≫ U.gen.hom.left) y ∈ A.L.U i :=
    r₅.symm ▸ hi trivial
  have key := (isoRelM_iff w _ k _ ht.1 _ ht.2.1 _ _).1 ht _ r.left y j i a₂ a₁
  rw [Category.comp_id, r₁, r₂, powVal_smul (π := groupBase G F) (g := UnifPre.gFK (G := G) F) e _ r.left y a₂,
    r₃] at key
  refine (toStk y).injective ?_
  have m₀ : (z ≫ U.gen.inv).left y ∈ (U.LG.L.pull (pullback.fst G.hom (jK R))).U (fun _ => j) ⊓
      (A.L.pull U.gen.hom.left).U (fun _ => i) := by
    rw [← r₁]; exact ⟨mem_pull.2 a₂, mem_pull.2 a₁⟩
  rw [zpow_natCast, Units.val_pow_eq_pow_val] at key
  rw [map_mul, map_mul, map_pow, toStk_valF (F := F) _ _ y m₀ (w.s (fun _ => j, fun _ => i))]
  have m₁ : (ptSecT A.A z).left y ∈ (LPow A.A A.L (k : ℤ) (TFK (R := R) F)).U (fun _ => i) := by
    refine mem_wchart.2 fun _ => ?_
    have : (ptSecT A.A z).left ≫ (snd (TFK (R := R) F) A.A).left = z.left :=
      congrArg (fun q => q.left) (lift_snd _ _ : ptSecT A.A z ≫ snd _ _ = _)
    have h' : ((ptSecT A.A z).left ≫ (snd (TFK (R := R) F) A.A).left) y ∈ A.L.U i := this.symm ▸ hi trivial
    exact h'
  refine Eq.trans ?_ (key.trans (congrArg _ (ThetaScalar.toStk_valF_gs _ _ y m₁ _).symm))
  refine congrArg₂ (· * ·) (toStk_eq y e) ?_
  refine (FormalValue.toStkA_valR_eq_gs _ _ y (FormalValue.top_le_secChart hj) _).trans ?_
  rw [← r₄]
  exact ((gs_pullFn _ _ _ _ y (mem_wchart.2 fun _ => a₂)).trans ((gs_pullFn _ _ _ _ y (mem_wchart.2 fun _ => a₂)).trans
    (by rw [Category.assoc]; rfl))).symm
end GlobalTheory.LevelRatio
