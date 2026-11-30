-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.Found.ordinaryRank_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:47.475486+00:00
-- url     : https://prove2.me/submissions/5023079a-3a1b-427a-a64e-9ce5b63d589b

import Mathlib
import Definitions.hex_d3.hex_a6.Def_ExplicitTensorBarrier694_Explicit_Tensors

open ExplicitTensorBarrier694.Explicit PiTensorProduct

namespace FDAux

variable {a b c : ℕ}

/-- The standard product basis of the tensor object space. -/
noncomputable def bas (a b c : ℕ) :
    Module.Basis (∀ l : Fin 3, Fin (modeDim a b c l)) ℂ
      (PiTensorProduct ℂ (fun l : Fin 3 => Fin (modeDim a b c l) → ℂ)) :=
  Basis.piTensorProduct (fun l => Pi.basisFun ℂ (Fin (modeDim a b c l)))

lemma repr_tprod (x : ∀ l : Fin 3, Fin (modeDim a b c l) → ℂ) (p : ∀ l : Fin 3, Fin (modeDim a b c l)) :
    (bas a b c).repr (tprod ℂ x) p = x 0 (p 0) * x 1 (p 1) * x 2 (p 2) := by
  simp [bas, Fin.prod_univ_three]

lemma repr_tensorObject (T : Tensor a b c) (p : ∀ l : Fin 3, Fin (modeDim a b c l)) :
    (bas a b c).repr (tensorObject T).t p = T (p 0) (p 1) (p 2) := by
  simp only [tensorObject]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    repr_tprod, smul_eq_mul]
  have key : ∀ (i0 : Fin a) (j0 : Fin b) (k0 : Fin c), ∑ x, ∑ y, ∑ z, T x y z *
      ((Pi.single x 1 : Fin a → ℂ) i0 * (Pi.single y 1 : Fin b → ℂ) j0 * (Pi.single z 1 : Fin c → ℂ) k0) = T i0 j0 k0 := by
    intro i0 j0 k0
    simp [Pi.single_apply, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, eq_comm]
  exact key (p 0) (p 1) (p 2)


/-- Linear map `w ↦ ∑ j, w j • x j`. -/
def Lmap {r n : ℕ} (x : Fin r → Fin n → ℂ) : (Fin r → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun w := ∑ j, w j • x j
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' t u := by simp [Finset.smul_sum, smul_smul]

lemma Lmap_single {r n : ℕ} (x : Fin r → Fin n → ℂ) (j : Fin r) :
    Lmap x (Pi.single j 1) = x j := by
  simp [Lmap, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

lemma repr_map_diag {r : ℕ} (f : ∀ l : Fin 3, (Fin r → ℂ) →ₗ[ℂ] (Fin (modeDim a b c l) → ℂ))
    (p : ∀ l : Fin 3, Fin (modeDim a b c l)) :
    (bas a b c).repr (PiTensorProduct.map f
      (∑ j : Fin r, tprod ℂ (fun _ : Fin 3 => (Pi.single j 1 : Fin r → ℂ)))) p =
      ∑ j, f 0 (Pi.single j 1) (p 0) * f 1 (Pi.single j 1) (p 1) * f 2 (Pi.single j 1) (p 2) := by
  simp [map_sum, repr_tprod]

/-- Index triple as a dependent index. -/
def idx (i : Fin a) (j : Fin b) (k : Fin c) : ∀ l : Fin 3, Fin (modeDim a b c l)
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => k

lemma restrict_iff (T : Tensor a b c) (r : ℕ) :
    MME.TensorObj.Restrict (tensorObject T) (MME.TensorObj.diagObj ℂ 3 r) ↔
      ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
        T = ∑ l, pure (x l) (y l) (z l) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun j => f 0 (Pi.single j 1 : Fin r → ℂ), fun j => f 1 (Pi.single j 1 : Fin r → ℂ),
      fun j => f 2 (Pi.single j 1 : Fin r → ℂ), ?_⟩
    funext i j k
    have h := congrArg (fun u => (bas a b c).repr u (idx i j k)) hf
    simp only [repr_tensorObject] at h
    change _ = T i j k at h
    rw [← h]
    have := repr_map_diag (a := a) (b := b) (c := c) (r := r) f (idx i j k)
    refine this.trans ?_
    simp only [Finset.sum_apply, ExplicitTensorBarrier694.Explicit.pure]
    rfl
  · rintro ⟨x, y, z, hT⟩
    let f : ∀ l : Fin 3, (Fin r → ℂ) →ₗ[ℂ] (Fin (modeDim a b c l) → ℂ) := fun l => match l with
      | ⟨0, _⟩ => Lmap x
      | ⟨1, _⟩ => Lmap y
      | ⟨2, _⟩ => Lmap z
    refine ⟨f, ?_⟩
    apply (bas a b c).repr.injective
    ext p
    change (bas a b c).repr (PiTensorProduct.map f (MME.TensorObj.diagObj ℂ 3 r).t) p =
      (bas a b c).repr (tensorObject T).t p
    rw [repr_tensorObject, hT]
    refine (repr_map_diag (a := a) (b := b) (c := c) (r := r) f p).trans ?_
    have key : ∀ (i0 : Fin a) (j0 : Fin b) (k0 : Fin c),
        (∑ l, pure (x l) (y l) (z l)) i0 j0 k0 = ∑ l, x l i0 * y l j0 * z l k0 := by
      intro i0 j0 k0
      simp [Finset.sum_apply, ExplicitTensorBarrier694.Explicit.pure]
    refine Eq.trans ?_ (key (p 0) (p 1) (p 2)).symm
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e1 := Lmap_single x j
    have e2 := Lmap_single y j
    have e3 := Lmap_single z j
    have key2 : ∀ (i0 : Fin a) (j0 : Fin b) (k0 : Fin c),
        Lmap x (Pi.single j 1) i0 * Lmap y (Pi.single j 1) j0 * Lmap z (Pi.single j 1) k0 =
          x j i0 * y j j0 * z j k0 := by
      intro i0 j0 k0; rw [e1, e2, e3]
    exact key2 (p 0) (p 1) (p 2)

lemma exists_decomp (T : Tensor a b c) :
    ∃ r, ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
      T = ∑ l, pure (x l) (y l) (z l) := by
  have h0 : T = ∑ p : Fin a × Fin b,
      pure (Pi.single p.1 1 : Fin a → ℂ) (Pi.single p.2 1 : Fin b → ℂ) (T p.1 p.2) := by
    funext i j k
    simp only [Finset.sum_apply, Fintype.sum_prod_type, ExplicitTensorBarrier694.Explicit.pure]
    simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq']
  refine ⟨a * b, fun q => Pi.single (finProdFinEquiv.symm q).1 1,
    fun q => Pi.single (finProdFinEquiv.symm q).2 1,
    fun q => T (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2, ?_⟩
  refine h0.trans ?_
  exact (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin a × Fin b =>
    pure (Pi.single p.1 1 : Fin a → ℂ) (Pi.single p.2 1 : Fin b → ℂ) (T p.1 p.2))).symm

lemma pad {r r' : ℕ} (h : r' ≤ r) (x : Fin r' → Fin a → ℂ) (y : Fin r' → Fin b → ℂ)
    (z : Fin r' → Fin c → ℂ) :
    ∃ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      ∑ l, pure (x l) (y l) (z l) = ∑ l, pure (x' l) (y' l) (z' l) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨Fin.append x (fun _ => 0), Fin.append y (fun _ => 0), Fin.append z (fun _ => 0), ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have : pure (0 : Fin a → ℂ) (0 : Fin b → ℂ) (0 : Fin c → ℂ) = 0 := by
    funext i j k; simp [ExplicitTensorBarrier694.Explicit.pure]
  simp [this]

end FDAux

theorem solution {a b c : ℕ} (T : Tensor a b c) (r : ℕ) :
    ordinaryRank T ≤ r ↔
      ∃ (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ),
        T = ∑ l, pure (x l) (y l) (z l) := by
  have hne : {r : ℕ | MME.TensorObj.Restrict (tensorObject T) (MME.TensorObj.diagObj ℂ 3 r)}.Nonempty := by
    obtain ⟨r0, x, y, z, h⟩ := FDAux.exists_decomp T
    exact ⟨r0, (FDAux.restrict_iff T r0).2 ⟨x, y, z, h⟩⟩
  show sInf {r : ℕ | MME.TensorObj.Restrict (tensorObject T) (MME.TensorObj.diagObj ℂ 3 r)} ≤ r ↔ _
  constructor
  · intro h
    obtain ⟨x, y, z, hT⟩ := (FDAux.restrict_iff T _).1 (Nat.sInf_mem hne)
    obtain ⟨x', y', z', h'⟩ := FDAux.pad h x y z
    exact ⟨x', y', z', hT.trans h'⟩
  · intro h
    exact Nat.sInf_le ((FDAux.restrict_iff T r).2 h)
