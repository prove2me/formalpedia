-- Prove2me | solution 1 for GlobalTheory.ZJ.KerSubgroup.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:29.261408+00:00
-- url     : https://prove2.me/submissions/d3ae62d1-9c87-4f9a-a28a-98ff2b9c2ddc

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_52.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosFieldStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMonHomGenericFibreKernelTorus
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_ZJ_KerSubgroup_exists_agree_locus
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_ZJ_SplitPull_appTop_appLE
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.KerSubgroup
open SplitPull
variable {S : Scheme.{0}} {H : Over S} [GrpObj H]
namespace GlobalTheory.ZJ.KerSubgroup
theorem _root_.solution [IsAffine S] [LocallyOfFiniteType H.hom] (C : Charts H.left) (a : {i // C.wt i = C.c₀})
    {d : ℕ} (j : Fin d → C.I) (he : ⊤ ≤ eSec H ⁻¹ᵁ C.W a) :
    ∃ (Z : Over S) (k₁ k₂ k₃ : Z ⟶ H), LocallyOfFiniteType Z.hom ∧ QuasiCompact Z.hom ∧
      Rel C a j k₁.left k₂.left k₃.left (1 : Z ⟶ H).left ∧
      ∀ (Y : Over S) (l₁ l₂ l₃ : Y ⟶ H), Rel C a j l₁.left l₂.left l₃.left (1 : Y ⟶ H).left →
        ∃ z : Y ⟶ Z, z ≫ k₁ = l₁ ∧ z ≫ k₂ = l₂ ∧ z ≫ k₃ = l₃ := by
  let W : Over S := Over.mk ((C.W a).ι ≫ H.hom)
  let inc : W ⟶ H := Over.homMk (C.W a).ι rfl
  have : IsAffine W.left := C.aff a
  have : LocallyOfFiniteType W.hom := inferInstanceAs (LocallyOfFiniteType ((C.W a).ι ≫ H.hom))
  have : QuasiCompact W.hom := inferInstance
  let X : Over S := W ⊗ W ⊗ W
  have hX₁ : LocallyOfFiniteType X.hom := by
    change LocallyOfFiniteType (pullback.fst W.hom (pullback.fst W.hom W.hom ≫ W.hom) ≫ W.hom)
    infer_instance
  have hX₂ : QuasiCompact X.hom := by
    change QuasiCompact (pullback.fst W.hom (pullback.fst W.hom W.hom ≫ W.hom) ≫ W.hom)
    infer_instance
  have hinc : ∀ p : X ⟶ W, ⊤ ≤ (p ≫ inc).left ⁻¹ᵁ C.W a := fun p x _ => (p.left x).2
  have h1 : ⊤ ≤ (1 : X ⟶ H).left ⁻¹ᵁ C.W a := (toUnit X).left.preimage_mono he
  let p₁ : X ⟶ W := fst _ _
  let p₂ : X ⟶ W := snd _ _ ≫ fst _ _
  let p₃ : X ⟶ W := snd _ _ ≫ snd _ _
  let E (p : X ⟶ W) (l : C.I) := ((p ≫ inc).left.appLE _ ⊤ (hinc p)).hom (C.r a l)
  let E₀ (l : C.I) := ((1 : X ⟶ H).left.appLE _ ⊤ h1).hom (C.r a l)
  let J := {l // C.wt l = C.c₀}
  obtain ⟨Z, m, hm, hZ, hu⟩ := exists_agree_locus X.left (J ⊕ J ⊕ J ⊕ Fin d)
    (Sum.elim (fun l => E p₁ l.1) (Sum.elim (fun l => E p₂ l.1) (Sum.elim (fun l => E p₃ l.1)
      fun n => E p₁ (j n) * E p₂ (j n))))
    (Sum.elim (fun l => E₀ l.1) (Sum.elim (fun l => E₀ l.1) (Sum.elim (fun l => E₀ l.1)
      fun n => E p₃ (j n) * E₀ (j n))))
  have key : ∀ (Y : Over S) (f : Y ⟶ X),
      Rel C a j (f ≫ p₁ ≫ inc).left (f ≫ p₂ ≫ inc).left (f ≫ p₃ ≫ inc).left (1 : Y ⟶ H).left ↔
      ((∀ l : J, f.left.appTop.hom (E p₁ l.1) = f.left.appTop.hom (E₀ l.1)) ∧
      (∀ l : J, f.left.appTop.hom (E p₂ l.1) = f.left.appTop.hom (E₀ l.1)) ∧
      (∀ l : J, f.left.appTop.hom (E p₃ l.1) = f.left.appTop.hom (E₀ l.1)) ∧
      ∀ n, f.left.appTop.hom (E p₁ (j n) * E p₂ (j n)) = f.left.appTop.hom (E p₃ (j n) * E₀ (j n))) := by
    intro Y f
    have g : ∀ p : X ⟶ W, ⊤ ≤ (f ≫ p ≫ inc).left ⁻¹ᵁ C.W a := fun p => f.left.preimage_mono (hinc p)
    have g1 : ⊤ ≤ (1 : Y ⟶ H).left ⁻¹ᵁ C.W a := (toUnit Y).left.preimage_mono he
    have e : ∀ p l, f.left.appTop.hom (E p l) = ((f ≫ p ≫ inc).left.appLE _ ⊤ (g p)).hom (C.r a l) :=
      fun p l => appTop_appLE _ _ _ rfl _ _ _ _
    have e₀ : ∀ l, f.left.appTop.hom (E₀ l) = ((1 : Y ⟶ H).left.appLE _ ⊤ g1).hom (C.r a l) :=
      fun l => appTop_appLE _ _ _ (by rw [← Over.comp_left, MonObj.comp_one]) _ _ _ _
    simp only [map_mul, e, e₀]
    constructor
    · rintro ⟨_, _, _, _, H₁, H₂⟩
      exact ⟨fun l => (H₁ l.1 l.2).1, fun l => (H₁ l.1 l.2).2.1, fun l => (H₁ l.1 l.2).2.2, H₂⟩
    · rintro ⟨H₁, H₂, H₃, H₄⟩
      exact ⟨g _, g _, g _, g1, fun l hl => ⟨H₁ ⟨l, hl⟩, H₂ ⟨l, hl⟩, H₃ ⟨l, hl⟩⟩, H₄⟩
  let m' : Over.mk (m ≫ X.hom) ⟶ X := Over.homMk m rfl
  refine ⟨Over.mk (m ≫ X.hom), m' ≫ p₁ ≫ inc, m' ≫ p₂ ≫ inc, m' ≫ p₃ ≫ inc,
    inferInstanceAs (LocallyOfFiniteType (m ≫ X.hom)), inferInstanceAs (QuasiCompact (m ≫ X.hom)),
    (key _ m').2 ⟨fun l => hZ (.inl l), fun l => hZ (.inr (.inl l)), fun l => hZ (.inr (.inr (.inl l))),
      fun l => hZ (.inr (.inr (.inr l)))⟩, fun Y l₁ l₂ l₃ hl => ?_⟩
  have lf : ∀ l : Y ⟶ H, ⊤ ≤ l.left ⁻¹ᵁ C.W a → ∃ q : Y ⟶ W, q ≫ inc = l := by
    intro l h
    have hr : Set.range l.left ⊆ Set.range (C.W a).ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact h trivial
    refine ⟨Over.homMk (IsOpenImmersion.lift (C.W a).ι l.left hr) ?_, ?_⟩
    · change _ ≫ (C.W a).ι ≫ H.hom = _
      rw [IsOpenImmersion.lift_fac_assoc, Over.w]
    · ext1
      exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨q₁, rfl⟩ := lf l₁ hl.1
  obtain ⟨q₂, rfl⟩ := lf l₂ hl.2.1
  obtain ⟨q₃, rfl⟩ := lf l₃ hl.2.2.1
  let f : Y ⟶ X := lift q₁ (lift q₂ q₃)
  have f₁ : f ≫ p₁ ≫ inc = q₁ ≫ inc := by simp [f, p₁]
  have f₂ : f ≫ p₂ ≫ inc = q₂ ≫ inc := by simp [f, p₂]
  have f₃ : f ≫ p₃ ≫ inc = q₃ ≫ inc := by simp [f, p₃]
  rw [← f₁, ← f₂, ← f₃] at hl ⊢
  obtain ⟨H₁, H₂, H₃, H₄⟩ := (key Y f).1 hl
  obtain ⟨z, hz⟩ := hu Y.left f.left (by
    rintro (l | l | l | l)
    exacts [H₁ l, H₂ l, H₃ l, H₄ l])
  let z' : Y ⟶ Over.mk (m ≫ X.hom) := Over.homMk z (by
    change z ≫ m ≫ X.hom = _
    rw [← Category.assoc, hz, Over.w])
  have hz' : z' ≫ m' = f := Over.OverMorphism.ext hz
  exact ⟨z', by rw [← Category.assoc z', hz'], by rw [← Category.assoc z', hz'], by rw [← Category.assoc z', hz']⟩
end GlobalTheory.ZJ.KerSubgroup
