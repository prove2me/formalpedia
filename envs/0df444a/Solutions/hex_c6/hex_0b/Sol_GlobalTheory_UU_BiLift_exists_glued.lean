-- Prove2me | solution 1 for GlobalTheory.UU.BiLift.exists_glued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:38:39.758891+00:00
-- url     : https://prove2.me/submissions/cf299de0-c8f8-4c43-ba8e-5605091848c0

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_2c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullLam
import Definitions.hex_66.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfGroupLike
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_06.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMemOfPoints
import Definitions.hex_ea.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivLiftOfIsNilpotent
import Theorems.hex_ec.hex_80.Thm_GlobalTheory_UU_BiLift_lift_unique
import Theorems.hex_fa.hex_82.Thm_GlobalTheory_UU_BiLift_exists_lift_affine
import Theorems.hex_62.hex_32.Thm_GlobalTheory_UU_BiLift_exists_opn_lift
import Theorems.hex_14.hex_a6.Thm_GlobalTheory_UU_BiLift_exists_opn_res
import Theorems.hex_21.hex_45.Thm_GlobalTheory_UU_BiLift_exists_affine_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bf.hex_81.Thm_GlobalTheory_UU_BiLift_exists_pull_lam
import Theorems.hex_3e.hex_39.Thm_GlobalTheory_UU_BiTransport_lift_lam
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_dd.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0


section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.UU.BiLift
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X]
  {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
set_option hygiene false in
local notation "𝕋" => splitTorus (Spec (CommRingCat.of A)) X
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
variable {c i s₀}
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
private theorem comp_opnI_mem {S : Scheme.{0}} {Z Y : Over S} (U : Y.left.Opens) (y : Z ⟶ opn Y U) (z : Z.left) :
    (y ≫ opnι Y U).left z ∈ U := by
  exact (y.left z).2
end GlobalTheory.UU.BiLift
namespace GlobalTheory.UU
end GlobalTheory.UU
end
end

set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.BiLift
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X]
  {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
set_option hygiene false in
local notation "𝕋" => splitTorus (Spec (CommRingCat.of A)) X
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
variable {c i s₀}
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
include h₀ l₀
namespace GlobalTheory.UU.BiLift
theorem _root_.solution [IsMonHom i] (hJ : IsNilpotent J) :
    ∃ s : LB.Gen (LB.LinComb L.L (lamφ i) Oε), s.IsGen ∧ ∀ U : G.left.affineOpens, ∃ s',
      Reduces i s₀ (opnι G U.1) s' ∧ LawOne c i (opnι G U.1) s' ∧
      ∀ (Z : Over (Spec (CommRingCat.of A))) (t : Z ⟶ 𝕋) (y : Z ⟶ opn G U.1) (z : Z.left) (I), Good L.L z I →
        val s (lift t (y ≫ opnι G U.1)).left z I = val s' (lift t y).left z I := by
  have hL : L.L.IsLB := L.3
  have ex : ∀ U : G.left.affineOpens, ∃ s' : LB.Gen (LB.LinComb L.L
      (lam (fst 𝕋 (opn G U.1) ≫ i) (snd 𝕋 (opn G U.1) ≫ opnι G U.1)) Oε),
      s'.IsGen ∧ Reduces i s₀ (opnι G U.1) s' ∧ LawOne c i (opnι G U.1) s' := fun U => by
    have : IsAffine (opn G U.1).left := U.2
    exact exists_lift_affine h₀ l₀ hJ (opnι G U.1)
  choose s' gs' rs' ls' using ex
  let Wo : G.left.affineOpens → (𝕋 ⊗ G).left.Opens := fun U => (snd 𝕋 G).left ⁻¹ᵁ U.1
  have hcov : ∀ y, ∃ U, y ∈ Wo U := fun y => by
    obtain ⟨U, hU⟩ := exists_affine_mem ((snd 𝕋 G).left y)
    exact ⟨U, hU⟩
  have exy : ∀ U : G.left.affineOpens, ∃ y : opn (𝕋 ⊗ G) (Wo U) ⟶ opn G U.1,
      y ≫ opnι G U.1 = opnι (𝕋 ⊗ G) (Wo U) ≫ snd 𝕋 G := fun U => exists_opn_res (snd 𝕋 G) U.1
  choose yU hyU using exy
  let κ : ∀ U : G.left.affineOpens, opn (𝕋 ⊗ G) (Wo U) ⟶ 𝕋 ⊗ opn G U.1 :=
    fun U => lift (opnι (𝕋 ⊗ G) (Wo U) ≫ fst 𝕋 G) (yU U)
  have hκ1 : ∀ U, κ U ≫ fst 𝕋 (opn G U.1) = opnι (𝕋 ⊗ G) (Wo U) ≫ fst 𝕋 G := fun U => lift_fst _ _
  have hκ2 : ∀ U, κ U ≫ snd 𝕋 (opn G U.1) ≫ opnι G U.1 = opnι (𝕋 ⊗ G) (Wo U) ≫ snd 𝕋 G := fun U => by
    rw [← Category.assoc, lift_snd, hyU]
  have loc : ∀ U : G.left.affineOpens, ∃ t : LB.Gen (LB.LinComb L.L (fun k => (Wo U).ι ≫ lamφ i k) Oε),
      t.IsGen ∧ ∀ (Z : Scheme.{0}) (q : Z ⟶ (Wo U).toScheme) (z : Z) (I), Good L.L z I →
        val t q z I = val (s' U) (q ≫ (κ U).left) z I := fun U => by
    obtain ⟨σ, gσ, vσ⟩ := exists_pull_lam (κ U) (a' := (opnι (𝕋 ⊗ G) (Wo U) ≫ fst 𝕋 G) ≫ i)
      (x' := opnι (𝕋 ⊗ G) (Wo U) ≫ snd 𝕋 G) (by rw [← Category.assoc, hκ1]) (hκ2 U) (s' U) (gs' U)
    have hk : ∀ k, (Wo U).ι ≫ lamφ i k =
        lam ((opnι (𝕋 ⊗ G) (Wo U) ≫ fst 𝕋 G) ≫ i) (opnι (𝕋 ⊗ G) (Wo U) ≫ snd 𝕋 G) k := by
      intro k
      change (opnι (𝕋 ⊗ G) (Wo U)).left ≫ lamφ i k = _
      have e' : (opnι (𝕋 ⊗ G) (Wo U)).left ≫ lamφ i k =
          (lift (opnι (𝕋 ⊗ G) (Wo U) ≫ fst 𝕋 G) (opnι (𝕋 ⊗ G) (Wo U) ≫ snd 𝕋 G)).left ≫ lamφ i k := by
        first
        | rw [lift_comp_fst_snd]
        | (congr 2; ext <;> simp)
      rw [e', BiTransport.lift_lam]
      fin_cases k <;> rfl
    obtain ⟨t, gt, vt⟩ := exists_gen hL (φ' := fun k => (Wo U).ι ≫ lamφ i k) (ε' := Oε)
      (fun V _ q => Finset.prod_congr rfl fun k _ => by simp only [hk]) σ gσ
    exact ⟨t, gt, fun Z q z I hI => (vt Z q z I hI).trans (vσ Z q z I hI)⟩
  choose tU gtU vtU using loc
  have agree : ∀ (U V : G.left.affineOpens) (Z : Scheme.{0}) (r : Z ⟶ (Wo U).toScheme) (r' : Z ⟶ (Wo V).toScheme)
      (z : Z) (I), Good L.L z I → r ≫ (Wo U).ι = r' ≫ (Wo V).ι → val (tU U) r z I = val (tU V) r' z I := by
    intro U V Z r r' z I hI hrr
    rw [vtU U Z r z I hI, vtU V Z r' z I hI]
    let FinalForm : Over (Spec (CommRingCat.of A)) := Over.mk (r ≫ (Wo U).ι ≫ (𝕋 ⊗ G).hom)
    have w1 : (r ≫ (κ U).left) ≫ (𝕋 ⊗ opn G U.1).hom = FinalForm.hom := by
      first
      | (erw [Category.assoc, Over.w (κ U)]; rfl)
      | (simp only [Category.assoc, Over.w]; rfl)
    have w2 : (r' ≫ (κ V).left) ≫ (𝕋 ⊗ opn G V.1).hom = FinalForm.hom := by
      first
      | erw [Category.assoc, Over.w (κ V)]
      | simp only [Category.assoc, Over.w]
      show r' ≫ (Wo V).ι ≫ (𝕋 ⊗ G).hom = r ≫ (Wo U).ι ≫ (𝕋 ⊗ G).hom
      rw [← Category.assoc, ← hrr, Category.assoc]
    let ρ : FinalForm ⟶ 𝕋 ⊗ opn G U.1 := Over.homMk (r ≫ (κ U).left) w1
    let ρ' : FinalForm ⟶ 𝕋 ⊗ opn G V.1 := Over.homMk (r' ≫ (κ V).left) w2
    have a1 : ∀ U : G.left.affineOpens, (κ U).left ≫ (fst 𝕋 (opn G U.1)).left = (Wo U).ι ≫ (fst 𝕋 G).left :=
      fun U => by
        have := congrArg Over.Hom.left (hκ1 U)
        simp only [Over.comp_left] at this
        exact this
    have a2 : ∀ U : G.left.affineOpens, (κ U).left ≫ (snd 𝕋 (opn G U.1)).left ≫ (opnι G U.1).left =
        (Wo U).ι ≫ (snd 𝕋 G).left :=
      fun U => by
        have := congrArg Over.Hom.left (hκ2 U)
        simp only [Over.comp_left] at this
        exact this
    have hf : ρ ≫ fst 𝕋 (opn G U.1) = ρ' ≫ fst 𝕋 (opn G V.1) := by
      apply Over.OverMorphism.ext
      have e1 : (ρ ≫ fst 𝕋 (opn G U.1)).left = r ≫ (Wo U).ι ≫ (fst 𝕋 G).left := by
        show (r ≫ (κ U).left) ≫ (fst 𝕋 (opn G U.1)).left = _
        erw [Category.assoc, a1 U]
      have e2 : (ρ' ≫ fst 𝕋 (opn G V.1)).left = r' ≫ (Wo V).ι ≫ (fst 𝕋 G).left := by
        show (r' ≫ (κ V).left) ≫ (fst 𝕋 (opn G V.1)).left = _
        erw [Category.assoc, a1 V]
      rw [e1, e2, ← Category.assoc, hrr, Category.assoc]
    have hs : (ρ ≫ snd 𝕋 (opn G U.1)) ≫ opnι G U.1 = (ρ' ≫ snd 𝕋 (opn G V.1)) ≫ opnι G V.1 := by
      apply Over.OverMorphism.ext
      have e1 : ((ρ ≫ snd 𝕋 (opn G U.1)) ≫ opnι G U.1).left = r ≫ (Wo U).ι ≫ (snd 𝕋 G).left := by
        show ((r ≫ (κ U).left) ≫ (snd 𝕋 (opn G U.1)).left) ≫ (opnι G U.1).left = _
        erw [Category.assoc, Category.assoc, a2 U]
      have e2 : ((ρ' ≫ snd 𝕋 (opn G V.1)) ≫ opnι G V.1).left = r' ≫ (Wo V).ι ≫ (snd 𝕋 G).left := by
        show ((r' ≫ (κ V).left) ≫ (snd 𝕋 (opn G V.1)).left) ≫ (opnι G V.1).left = _
        erw [Category.assoc, Category.assoc, a2 V]
      rw [e1, e2, ← Category.assoc, hrr, Category.assoc]
    have key := lift_unique hJ (gs' U) (gs' V) (rs' U) (rs' V) (ls' U) (ls' V) (ρ ≫ fst 𝕋 (opn G U.1))
      (ρ ≫ snd 𝕋 (opn G U.1)) (ρ' ≫ snd 𝕋 (opn G V.1)) hs z I hI
    rw [lift_comp_fst_snd, hf, lift_comp_fst_snd] at key
    exact key
  obtain ⟨u, hu, hv⟩ := glue_gen hL (lamφ i) Oε Wo hcov tU gtU agree
  refine ⟨u, hu, fun U => ⟨s' U, rs' U, ls' U, fun Z t y z I hI => ?_⟩⟩
  obtain ⟨q, hq⟩ := exists_opn_lift (lift t (y ≫ opnι G U.1)) (Wo U) fun p => by
    show (snd 𝕋 G).left ((lift t (y ≫ opnι G U.1)).left p) ∈ U.1
    have e2 : (lift t (y ≫ opnι G U.1) ≫ snd 𝕋 G) = y ≫ opnι G U.1 := lift_snd _ _
    have e3 := congrArg (fun g => g.left p) e2
    simp only [Over.comp_left] at e3
    first
    | (erw [← e3] at *; exact comp_opnI_mem U.1 y p)
    | (rw [← Scheme.Hom.comp_apply, e3]; exact comp_opnI_mem U.1 y p)
    | exact e3 ▸ comp_opnI_mem U.1 y p
  have hq' : (lift t (y ≫ opnι G U.1)).left = q.left ≫ (Wo U).ι := by
    rw [← hq]; rfl
  have hqκ : q ≫ κ U = lift t y := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hκ1, ← Category.assoc, hq, lift_fst, lift_fst]
    · apply (cancel_mono (opnι G U.1)).1
      rw [Category.assoc, Category.assoc, hκ2, ← Category.assoc, hq, lift_snd, lift_snd]
  rw [hq']
  refine (hv U Z.left q.left z I hI).trans ?_
  rw [vtU U Z.left q.left z I hI]
  exact congrArg (fun m => val (s' U) m z I) (congrArg Over.Hom.left hqκ)
end GlobalTheory.UU.BiLift
