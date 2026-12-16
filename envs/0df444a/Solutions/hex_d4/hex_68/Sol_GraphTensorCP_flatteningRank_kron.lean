-- Prove2me | solution 1 for GraphTensorCP_flatteningRank_kron
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T03:12:29.596515+00:00
-- url     : https://prove2.me/submissions/8f79ba34-b60c-4b16-a8b3-487460dcdc83

import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Definitions.hex_95.hex_78.Def_mme_flattening

universe u

open PiTensorProduct TensorProduct Module

private lemma interchange_tprod {K : Type u} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  rw [MME.interchange, PiTensorProduct.lift.tprod]
  change PiTensorProduct.lift (MME.interchangeInner v) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

private noncomputable def interchangeEquiv {K : Type u} [Field K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V W : ι → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)] :
    PiTensorProduct K V ⊗[K] PiTensorProduct K W ≃ₗ[K]
      PiTensorProduct K (fun i => V i ⊗[K] W i) :=
  let bV := fun i => Module.Free.chooseBasis K (V i)
  let bW := fun i => Module.Free.chooseBasis K (W i)
  let B₁ : Basis _ K (PiTensorProduct K V ⊗[K] PiTensorProduct K W) :=
    (Basis.piTensorProduct bV).tensorProduct (R := K) (Basis.piTensorProduct bW)
  let B₂ : Basis _ K (PiTensorProduct K (fun i => V i ⊗[K] W i)) :=
    Basis.piTensorProduct (fun i => (bV i).tensorProduct (R := K) (bW i))
  let fwd : PiTensorProduct K V ⊗[K] PiTensorProduct K W →ₗ[K]
      PiTensorProduct K (fun i => V i ⊗[K] W i) :=
    TensorProduct.lift (MME.interchange (K := K))
  let inv : PiTensorProduct K (fun i => V i ⊗[K] W i) →ₗ[K]
      PiTensorProduct K V ⊗[K] PiTensorProduct K W :=
    B₂.constr K fun q =>
      tprod K (fun i => bV i (q i).1) ⊗ₜ[K] tprod K (fun i => bW i (q i).2)
  LinearEquiv.ofLinearMap fwd inv
    (by
      refine B₂.ext fun q => ?_
      change fwd (inv (B₂ q)) = B₂ q
      dsimp only [inv, fwd]
      rw [B₂.constr_basis K, TensorProduct.lift.tmul, interchange_tprod,
        Basis.piTensorProduct_apply]
      congr 1; funext i
      exact ((bV i).tensorProduct_apply (bW i) (q i).1 (q i).2).symm)
    (by
      refine B₁.ext fun ⟨fV, fW⟩ => ?_
      change inv (fwd (B₁ (fV, fW))) = B₁ (fV, fW)
      dsimp only [fwd, inv, B₁]
      rw [Basis.tensorProduct_apply, Basis.piTensorProduct_apply, Basis.piTensorProduct_apply,
        TensorProduct.lift.tmul, interchange_tprod]
      have hq : tprod K (fun i => bV i (fV i) ⊗ₜ[K] bW i (fW i)) =
          B₂ (fun i => (fV i, fW i)) := by
        rw [Basis.piTensorProduct_apply]
        congr 1; funext i
        exact ((bV i).tensorProduct_apply (bW i) (fV i) (fW i)).symm
      rw [hq, B₂.constr_basis K])

private lemma splitTensorEquiv_interchange {K : Type u} [Field K] {d : ℕ}
    (σ : MME.Split (Fin d)) {V W : Fin d → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (tx : PiTensorProduct K V) (ty : PiTensorProduct K W) :
    MME.splitTensorEquiv σ (MME.interchange tx ty) =
      TensorProduct.map (TensorProduct.lift MME.interchange)
        (TensorProduct.lift MME.interchange)
        (TensorProduct.tensorTensorTensorComm K _ _ _ _
          (MME.splitTensorEquiv σ tx ⊗ₜ[K] MME.splitTensorEquiv σ ty)) := by
  induction tx using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, ← TensorProduct.smul_tmul',
      map_smul, map_smul]
    congr 1
    induction ty using PiTensorProduct.induction_on with
    | smul_tprod s w =>
      rw [map_smul, map_smul, map_smul, TensorProduct.tmul_smul, map_smul, map_smul]
      congr 1
      rw [interchange_tprod, MME.splitTensorEquiv_tprod, MME.splitTensorEquiv_tprod,
        MME.splitTensorEquiv_tprod]
      change _ = TensorProduct.map (TensorProduct.lift MME.interchange)
        (TensorProduct.lift MME.interchange)
        (TensorProduct.tensorTensorTensorComm K _ _ _ _
          ((tprod K (fun i : σ.S => v i) ⊗ₜ[K] tprod K (fun i : MME.Sc σ => v i)) ⊗ₜ[K]
           (tprod K (fun i : σ.S => w i) ⊗ₜ[K] tprod K (fun i : MME.Sc σ => w i))))
      rw [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        interchange_tprod, interchange_tprod]
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.tmul_add, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ih₁, ih₂]

private lemma tensorToDualHom_comm_dualDistrib {K : Type u} [Field K]
    {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup B₁] [Module K B₁]
    [AddCommGroup A₂] [Module K A₂] [AddCommGroup B₂] [Module K B₂]
    (u : A₁ ⊗[K] B₁) (v : A₂ ⊗[K] B₂) :
    (MME.tensorToDualHom K (A₁ ⊗[K] A₂) (B₁ ⊗[K] B₂)
      (TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂ (u ⊗ₜ[K] v))).comp
        (TensorProduct.dualDistrib K A₁ A₂) =
      TensorProduct.map (MME.tensorToDualHom K A₁ B₁ u) (MME.tensorToDualHom K A₂ B₂ v) := by
  ext g h
  change MME.tensorToDualHom K (A₁ ⊗[K] A₂) (B₁ ⊗[K] B₂)
    (TensorProduct.tensorTensorTensorComm K A₁ B₁ A₂ B₂ (u ⊗ₜ[K] v))
    (TensorProduct.dualDistrib K A₁ A₂ (g ⊗ₜ[K] h)) =
    TensorProduct.map (MME.tensorToDualHom K A₁ B₁ u) (MME.tensorToDualHom K A₂ B₂ v) (g ⊗ₜ[K] h)
  rw [TensorProduct.map_tmul]
  induction u using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
  | tmul a₁ b₁ =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
    | tmul a₂ b₂ =>
      rw [TensorProduct.tensorTensorTensorComm_tmul, MME.tensorToDualHom_tmul,
        MME.tensorToDualHom_tmul, MME.tensorToDualHom_tmul,
        TensorProduct.dualDistrib_apply, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, mul_comm]
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, TensorProduct.add_tmul,
      ih₁, ih₂]

private lemma finrank_range_tensorProduct_map {K : Type u} [Field K]
    {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup B₁] [Module K B₁]
    [AddCommGroup A₂] [Module K A₂] [AddCommGroup B₂] [Module K B₂]
    (f₁ : A₁ →ₗ[K] B₁) (f₂ : A₂ →ₗ[K] B₂) :
    Module.finrank K (LinearMap.range (TensorProduct.map f₁ f₂)) =
      Module.finrank K (LinearMap.range f₁) * Module.finrank K (LinearMap.range f₂) := by
  set R₁ := LinearMap.range f₁
  set R₂ := LinearMap.range f₂
  have hcomp : TensorProduct.map f₁ f₂ =
      (TensorProduct.map R₁.subtype R₂.subtype).comp
        (TensorProduct.map f₁.rangeRestrict f₂.rangeRestrict) := by
    rw [← TensorProduct.map_comp]; rfl
  have hsurj₁ : Function.Surjective f₁.rangeRestrict := fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩
  have hsurj₂ : Function.Surjective f₂.rangeRestrict := fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩
  have hsurj : Function.Surjective (TensorProduct.map f₁.rangeRestrict f₂.rangeRestrict) :=
    TensorProduct.map_surjective hsurj₁ hsurj₂
  have hrange : LinearMap.range (TensorProduct.map f₁ f₂) =
      LinearMap.range (TensorProduct.map R₁.subtype R₂.subtype) := by
    rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  obtain ⟨l₁, hl₁⟩ := R₁.subtype.exists_leftInverse_of_injective R₁.ker_subtype
  obtain ⟨l₂, hl₂⟩ := R₂.subtype.exists_leftInverse_of_injective R₂.ker_subtype
  have hinj : Function.Injective (TensorProduct.map R₁.subtype R₂.subtype) := by
    have hleft : (TensorProduct.map l₁ l₂).comp (TensorProduct.map R₁.subtype R₂.subtype) =
        LinearMap.id := by
      rw [← TensorProduct.map_comp, hl₁, hl₂, TensorProduct.map_id]
    exact Function.LeftInverse.injective (LinearMap.congr_fun hleft)
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_tensorProduct]

theorem solution {K : Type u} [Field K] {d : ℕ}
    (σ : MME.Split (Fin d)) (X Y : MME.TensorObj K d) :
    MME.flatteningRank σ (MME.TensorObj.kron X Y) =
      MME.flatteningRank σ X * MME.flatteningRank σ Y := by
  let eS := interchangeEquiv (K := K) (fun i : σ.S => X.V i) (fun i : σ.S => Y.V i)
  let eSc := interchangeEquiv (K := K) (fun i : MME.Sc σ => X.V i) (fun i : MME.Sc σ => Y.V i)
  let M_XY := MME.tensorToDualHom K _ _
    (TensorProduct.tensorTensorTensorComm K _ _ _ _
      (MME.splitTensorEquiv σ X.t ⊗ₜ[K] MME.splitTensorEquiv σ Y.t))
  have heS : eS.toLinearMap = TensorProduct.lift (MME.interchange (K := K)) := rfl
  have heSc : eSc.toLinearMap = TensorProduct.lift (MME.interchange (K := K)) := rfl
  have hmap : MME.tensorToDualHom K
      (PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i))
      (PiTensorProduct K (fun i : MME.Sc σ => X.V i ⊗[K] Y.V i))
      (MME.splitTensorEquiv σ (MME.interchange X.t Y.t)) =
      eSc.toLinearMap.comp (M_XY.comp eS.toLinearMap.dualMap) := by
    ext f
    simp only [LinearMap.comp_apply]
    rw [splitTensorEquiv_interchange, ← heS, ← heSc]
    exact MME.tensorToDualHom_map eS.toLinearMap eSc.toLinearMap _ f
  have hdual_surj : Function.Surjective eS.toLinearMap.dualMap := by
    intro g
    refine ⟨g.comp eS.symm.toLinearMap, ?_⟩
    ext x; simp
  have hrank₁ : MME.flatteningRank σ (MME.TensorObj.kron X Y) =
      Module.finrank K (LinearMap.range M_XY) := by
    unfold MME.flatteningRank MME.flatteningMap
    change Module.finrank K (LinearMap.range
      (MME.tensorToDualHom K
        (PiTensorProduct K (fun i : σ.S => X.V i ⊗[K] Y.V i))
        (PiTensorProduct K (fun i : MME.Sc σ => X.V i ⊗[K] Y.V i))
        (MME.splitTensorEquiv σ (MME.interchange X.t Y.t)))) = _
    rw [hmap, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hdual_surj,
      Submodule.map_top, eSc.finrank_map_eq]
  have : Module.Finite K (PiTensorProduct K (fun i : σ.S => X.V i)) :=
    Module.Finite.of_basis
      (Basis.piTensorProduct (fun i => Module.Free.chooseBasis K (X.V i)))
  have : Module.Free K (PiTensorProduct K (fun i : σ.S => X.V i)) :=
    Module.Free.of_basis
      (Basis.piTensorProduct (fun i => Module.Free.chooseBasis K (X.V i)))
  have : Module.Finite K (PiTensorProduct K (fun i : σ.S => Y.V i)) :=
    Module.Finite.of_basis
      (Basis.piTensorProduct (fun i => Module.Free.chooseBasis K (Y.V i)))
  have : Module.Free K (PiTensorProduct K (fun i : σ.S => Y.V i)) :=
    Module.Free.of_basis
      (Basis.piTensorProduct (fun i => Module.Free.chooseBasis K (Y.V i)))
  have hsurj_d : Function.Surjective
      (TensorProduct.dualDistrib K
        (PiTensorProduct K (fun i : σ.S => X.V i))
        (PiTensorProduct K (fun i : σ.S => Y.V i))) :=
    (TensorProduct.dualDistribEquiv K
      (PiTensorProduct K (fun i : σ.S => X.V i))
      (PiTensorProduct K (fun i : σ.S => Y.V i))).surjective
  have hrange₂ : LinearMap.range M_XY =
      LinearMap.range (TensorProduct.map (MME.flatteningMap σ X) (MME.flatteningMap σ Y)) := by
    dsimp only [MME.flatteningMap]
    rw [← tensorToDualHom_comm_dualDistrib (MME.splitTensorEquiv σ X.t)
      (MME.splitTensorEquiv σ Y.t)]
    change LinearMap.range M_XY = LinearMap.range (M_XY.comp (TensorProduct.dualDistrib K _ _))
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj_d, Submodule.map_top]
  rw [hrank₁, hrange₂, finrank_range_tensorProduct_map]
  rfl
