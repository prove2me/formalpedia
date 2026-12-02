-- Prove2me | solution 1 for GlobalTheory.TorsorColim.exists_action_model_of_isColimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:03.40966+00:00
-- url     : https://prove2.me/submissions/1eb17267-db2f-445a-aa08-8e85ce84ffd0

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_7f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsColimitPushoutUnder
import Definitions.hex_7b.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFiltered
import Theorems.hex_b2.hex_cd.Thm_GlobalTheory_TorsorColim_exists_stage_action
import Theorems.hex_64.hex_70.Thm_GlobalTheory_TorsorColim_finitePresentation_of_isPushout
import Theorems.hex_36.hex_59.Thm_GlobalTheory_TorsorColim_exists_algEquiv_of_isPushout
import Theorems.hex_d0.hex_57.Thm_GlobalTheory_BaseChangeColim_exists_isColimit_pushout_under
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_TorsorColim_prodMapOf_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsorColim.bcAct_tmul
attribute [local simp] GlobalTheory.TorsorColim.prodMapOf_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim
namespace GlobalTheory.TorsorColim
theorem _root_.solution : ∀ (J : Type) [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{0}) (c : Cocone F),
    IsColimit c → ∀ (q : ℕ), 0 < q → ∀ (j : J) (A : Type) [CommRing A] [Algebra (F.obj j) A]
    [Algebra.FinitePresentation (F.obj j) A] (D : Type) [CommRing D] [Algebra c.pt D]
    (act : Multiplicative (ZMod q) →* (D ≃ₐ[c.pt] D)),
    letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra;
    Nonempty (c.pt ⊗[F.obj j] A ≃ₐ[c.pt] D) →
    ∃ (k : J) (B : Type) (_ : CommRing B) (_ : Algebra (F.obj k) B)
      (_ : Algebra.FinitePresentation (F.obj k) B)
      (actB : Multiplicative (ZMod q) →* (B ≃ₐ[F.obj k] B)),
      letI : Algebra (F.obj k) c.pt := (c.ι.app k).hom.toAlgebra;
      ∃ e : c.pt ⊗[F.obj k] B ≃ₐ[c.pt] D, ∀ (g : Multiplicative (ZMod q)) (x : c.pt ⊗[F.obj k] B),
        e (GlobalTheory.TorsorColim.bcAct c.pt actB g x) = act g (e x) := by
  intro J _ _ F c hc q hq j A _ _ _ D _ _ act
  letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toAlgebra
  rintro ⟨e₀⟩
  haveI : NeZero q := ⟨hq.ne'⟩
  let φ : F.obj j ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap (F.obj j) A)
  have hφ : φ.hom.FinitePresentation := RingHom.finitePresentation_algebraMap.2 inferInstance
  let g₀ : c.pt ⟶ CommRingCat.of D := CommRingCat.ofHom (algebraMap c.pt D)
  let h₀ : CommRingCat.of A ⟶ CommRingCat.of D :=
    CommRingCat.ofHom (e₀.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := F.obj j) (A := c.pt) (B := A)).toRingHom)
  let ιc : ∀ k, F.obj k ⟶ c.pt := fun k => c.ι.app k
  have hsq : IsPushout φ (ιc j) h₀ g₀ := by
    refine (CommRingCat.isPushout_tensorProduct (F.obj j) c.pt A).flip.of_iso (Iso.refl _)
      (Iso.refl _) (Iso.refl _) e₀.toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · ext x
      exact e₀.commutes x
  obtain ⟨E, ι, u, v, ⟨hE⟩, hk⟩ :=
    GlobalTheory.BaseChangeColim.exists_isColimit_pushout_under J F c hc j _ _ φ h₀ g₀ hsq
  let τ : Multiplicative (ZMod q) → (CommRingCat.of D ⟶ CommRingCat.of D) := fun g =>
    CommRingCat.ofHom (act g).toRingEquiv.toRingHom
  have hτ : ∀ g, g₀ ≫ τ g = g₀ := fun g => by
    ext x
    exact (act g).commutes x
  let ι' : ∀ k, E.obj k ⟶ CommRingCat.of D := fun k => ι.app k
  let u' : ∀ k : Under j, F.obj k.right ⟶ E.obj k := fun k => u.app k
  let v' : ∀ k : Under j, CommRingCat.of A ⟶ E.obj k := fun k => v.app k
  have hu : ∀ k, u' k ≫ ι' k = ιc k.right ≫ g₀ := fun k => (hk k).2.2
  have hv : ∀ k, v' k ≫ ι' k = h₀ := fun k => (hk k).2.1
  have hpo : ∀ k : Under j, IsPushout φ (F.map k.hom) (v' k) (u' k) := fun k => (hk k).1
  obtain ⟨m, σ, σ1, σm, σu, σι⟩ := exists_stage_action (Under.forget j ⋙ F) E
    (fun k => F.map k.hom) φ hφ u v hpo (Cocone.mk _ ι) hE τ
    (by
      ext x
      change act 1 x = x
      simp)
    (fun g h => by
      ext x
      change act (g * h) x = act g (act h x)
      simp)
    (fun g k => by
      change u' k ≫ ι' k ≫ τ g = u' k ≫ ι' k
      rw [reassoc_of% hu, hτ, hu])
  letI : Algebra (F.obj m.right) (E.obj m) := (u' m).hom.toAlgebra
  letI : Algebra (F.obj m.right) c.pt := (c.ι.app m.right).hom.toAlgebra
  let σ' : Multiplicative (ZMod q) →* (E.obj m →ₐ[F.obj m.right] E.obj m) :=
    { toFun := fun g => ⟨(σ g).hom, fun x => congr(($(σu g)).hom x)⟩
      map_one' := AlgHom.ext fun x => congr(($σ1).hom x)
      map_mul' := fun g h => AlgHom.ext fun x => congr(($(σm g h)).hom x) }
  have hsq' : IsPushout (u' m) (ιc m.right) (ι' m) g₀ := by
    have hcw : F.map m.hom ≫ ιc m.right = ιc j := c.w m.hom
    refine IsPushout.of_top ?_ (hu m) (hpo m)
    rw [hv]
    exact hcw ▸ hsq
  obtain ⟨e, he⟩ := exists_algEquiv_of_isPushout (R := F.obj m.right) (C := c.pt) (B := E.obj m)
    (D := D) (ι' m).hom hsq'.flip
  refine ⟨m.right, E.obj m, inferInstance, inferInstance,
    finitePresentation_of_isPushout (hpo m) hφ,
    (AlgEquiv.algHomUnitsEquiv _ _).toMonoidHom.comp σ'.toHomUnits, e, fun g x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s b =>
    rw [bcAct_tmul, he, he, map_mul, AlgEquiv.commutes]
    congr 1
    exact congr(($(σι g)).hom b)
end GlobalTheory.TorsorColim
