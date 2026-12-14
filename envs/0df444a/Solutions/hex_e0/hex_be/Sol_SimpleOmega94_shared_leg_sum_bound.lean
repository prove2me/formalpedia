-- Prove2me | solution 1 for SimpleOmega94.shared_leg_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:05:30.677137+00:00
-- url     : https://prove2.me/submissions/143663ab-0c76-4d72-9e33-8121cc935df5

import Definitions.hex_33.hex_e0.Def_SimpleOmega94_PolyMul
import Theorems.hex_75.hex_5e.Thm_SimpleOmega94_spectrum_poly_degeneration
import Mathlib.LinearAlgebra.Lagrange

set_option autoImplicit false

universe u

open MME SimpleOmega94 PiTensorProduct TensorProduct BigOperators

namespace SimpleOmega94.SharedLegSum

/-! ## Step 1: Polynomial multiplication rank bound `polyMulObj K a b ≤ diagObj K 3 (a + b)` -/

private lemma tprod_mkVec_expand {K : Type u} [Field K] {a b c : ℕ}
    (u : Fin a → K) (v : Fin b → K) (w : Fin c → K) :
    tprod K (mkVec u v w) =
      ∑ i : Fin a, ∑ j : Fin b, ∑ ℓ : Fin c,
        (u i * v j * w ℓ) •
          tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K)) (Pi.single ℓ (1 : K))) := by
  have hu : u = ∑ i : Fin a, u i • (Pi.single i (1 : K) : Fin a → K) := by
    ext x; simp [Pi.single_apply]
  have hv : v = ∑ j : Fin b, v j • (Pi.single j (1 : K) : Fin b → K) := by
    ext x; simp [Pi.single_apply]
  have hw : w = ∑ ℓ : Fin c, w ℓ • (Pi.single ℓ (1 : K) : Fin c → K) := by
    ext x; simp [Pi.single_apply]
  let f := mkVec u v w
  have s0 : tprod K f = ∑ i : Fin a, u i • tprod K (Function.update f 0 (Pi.single i (1 : K))) := by
    have hf0 : f = Function.update f 0 (∑ i : Fin a, u i • (Pi.single i (1 : K) : Fin a → K)) := by
      funext s; fin_cases s
      · simpa [f, mkVec] using hu
      · simp [f, mkVec]
      · simp [f, mkVec]
    conv_lhs => rw [hf0]
    rw [MultilinearMap.map_update_sum]
    exact Finset.sum_congr rfl fun i _ => MultilinearMap.map_update_smul _ _ _ _ _
  rw [s0]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f₁ := Function.update f 0 (Pi.single i (1 : K))
  have s1 : tprod K f₁ = ∑ j : Fin b, v j • tprod K (Function.update f₁ 1 (Pi.single j (1 : K))) := by
    have hf1 : f₁ = Function.update f₁ 1 (∑ j : Fin b, v j • (Pi.single j (1 : K) : Fin b → K)) := by
      funext s; fin_cases s
      · simp [f₁]
      · simpa [f₁, f, mkVec] using hv
      · simp [f₁]
    conv_lhs => rw [hf1]
    rw [MultilinearMap.map_update_sum]
    exact Finset.sum_congr rfl fun j _ => MultilinearMap.map_update_smul _ _ _ _ _
  rw [s1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f₂ := Function.update f₁ 1 (Pi.single j (1 : K))
  have s2 : tprod K f₂ = ∑ ℓ : Fin c, w ℓ • tprod K (Function.update f₂ 2 (Pi.single ℓ (1 : K))) := by
    have hf2 : f₂ = Function.update f₂ 2 (∑ ℓ : Fin c, w ℓ • (Pi.single ℓ (1 : K) : Fin c → K)) := by
      funext s; fin_cases s
      · simp [f₂]
      · simp [f₂]
      · simpa [f₂, f₁, f, mkVec] using hw
    conv_lhs => rw [hf2]
    rw [MultilinearMap.map_update_sum]
    exact Finset.sum_congr rfl fun ℓ _ => MultilinearMap.map_update_smul _ _ _ _ _
  rw [s2, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [smul_smul, smul_smul]
  congr 2; funext s; fin_cases s <;> simp [f₂, f₁, mkVec]

/-- Over an infinite field `K`, polynomial multiplication `polyMulObj K a b` restricts to the
diagonal tensor `diagObj K 3 (a + b)` via Lagrange interpolation at `a + b` distinct points. -/
private lemma polyMulObj_restrict_diag {K : Type u} [Field K] [Infinite K] (a b : ℕ) :
    TensorObj.Restrict (polyMulObj K a b) (TensorObj.diagObj K 3 (a + b)) := by
  set N := a + b
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let α : Fin N → K := fun q => emb q.1
  have hα_inj : Set.InjOn α ↑(Finset.univ : Finset (Fin N)) := by
    intro i _ j _ h
    exact Fin.ext (emb.injective h)
  let w : Fin N → Fin N → K := fun q ℓ => (Lagrange.basis Finset.univ α q).coeff ℓ.1
  have hlag : ∀ (i : Fin a) (j : Fin b) (ℓ : Fin N),
      ∑ q : Fin N, (α q) ^ i.1 * (α q) ^ j.1 * w q ℓ = if ℓ.1 = i.1 + j.1 then 1 else 0 := by
    intro i j ℓ
    let P : Polynomial K := Polynomial.X ^ (i.1 + j.1)
    have hdeg : P.degree < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
      have hlt : i.1 + j.1 < N := by omega
      exact_mod_cast hlt
    have hinterp : Lagrange.interpolate Finset.univ α (fun q => P.eval (α q)) = P :=
      (Lagrange.eq_interpolate hα_inj hdeg).symm
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff ℓ.1) hinterp
    simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      P, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at hcoeff
    have hmul : (∑ q : Fin N, (α q) ^ i.1 * (α q) ^ j.1 * w q ℓ) =
        ∑ q : Fin N, (α q) ^ (i.1 + j.1) * (Lagrange.basis Finset.univ α q).coeff ℓ.1 := by
      refine Finset.sum_congr rfl fun q _ => by rw [pow_add]
    rw [hmul, hcoeff]
  let f0 : (Fin N → K) →ₗ[K] (Fin a → K) :=
    { toFun := fun v i => ∑ q : Fin N, v q * (α q) ^ i.1
      map_add' := fun x y => by ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [mul_assoc, Finset.mul_sum] }
  let f1 : (Fin N → K) →ₗ[K] (Fin b → K) :=
    { toFun := fun v j => ∑ q : Fin N, v q * (α q) ^ j.1
      map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [mul_assoc, Finset.mul_sum] }
  let f2 : (Fin N → K) →ₗ[K] (Fin N → K) :=
    { toFun := fun v ℓ => ∑ q : Fin N, v q * w q ℓ
      map_add' := fun x y => by ext ℓ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext ℓ; simp [mul_assoc, Finset.mul_sum] }
  let f : ∀ s : Fin 3, (Fin N → K) →ₗ[K] mkSpaces (Fin a → K) (Fin b → K) (Fin N → K) s := fun s =>
    match s with
    | ⟨0, _⟩ => f0
    | ⟨1, _⟩ => f1
    | ⟨2, _⟩ => f2
  refine ⟨f, ?_⟩
  show PiTensorProduct.map f
      (∑ q : Fin N, tprod K (fun _ : Fin 3 => (Pi.single q (1 : K) : Fin N → K))) =
      ∑ i : Fin a, ∑ j : Fin b,
        tprod K (mkVec (Pi.single i (1 : K)) (Pi.single j (1 : K))
          (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin N) (1 : K)))
  rw [map_sum]
  have hq : ∀ q : Fin N,
      PiTensorProduct.map f (tprod K (fun _ : Fin 3 => (Pi.single q (1 : K) : Fin N → K))) =
        tprod K (mkVec (fun i : Fin a => (α q) ^ i.1) (fun j : Fin b => (α q) ^ j.1) (w q)) := by
    intro q
    rw [PiTensorProduct.map_tprod]
    congr 1; funext s
    match s with
    | ⟨0, _⟩ => ext i; simp [f, f0, Pi.single_apply]
    | ⟨1, _⟩ => ext j; simp [f, f1, Pi.single_apply]
    | ⟨2, _⟩ => ext ℓ; simp [f, f2, Pi.single_apply]
  rw [Finset.sum_congr rfl fun q _ => (hq q).trans (tprod_mkVec_expand _ _ _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hinner :
      (∑ ℓ : Fin N, ∑ q : Fin N, ((α q) ^ i.1 * (α q) ^ j.1 * w q ℓ) •
        tprod K (mkVec (Pi.single i (1 : K) : Fin a → K) (Pi.single j (1 : K) : Fin b → K) (Pi.single ℓ (1 : K) : Fin N → K))) =
      ∑ ℓ : Fin N, (if ℓ.1 = i.1 + j.1 then (1 : K) else 0) •
        tprod K (mkVec (Pi.single i (1 : K) : Fin a → K) (Pi.single j (1 : K) : Fin b → K) (Pi.single ℓ (1 : K) : Fin N → K)) := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.sum_smul, hlag i j ℓ]
  rw [hinner]
  let ℓ₀ : Fin N := ⟨i.1 + j.1, by omega⟩
  rw [Finset.sum_eq_single ℓ₀]
  · simp [ℓ₀]
  · intro ℓ _ hℓ
    have hne : ℓ.1 ≠ i.1 + j.1 := fun h => hℓ (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Step 2: Binary words of length `n` and weight `(r, m)` -/

/-- Binary words of length `n` with `r` left choices and `m` right choices (`r + m = n`). -/
private inductive Word : ℕ → ℕ → ℕ → Type
  | nil : Word 0 0 0
  | consL {n r m : ℕ} : Word n r m → Word (n + 1) (r + 1) m
  | consR {n r m : ℕ} : Word n r m → Word (n + 1) r (m + 1)
  deriving DecidableEq

private def wordList : (n r m : ℕ) → List (Word n r m)
  | 0, 0, 0 => [.nil]
  | 0, _ + 1, _ => []
  | 0, 0, _ + 1 => []
  | _ + 1, 0, 0 => []
  | n + 1, r + 1, 0 => (wordList n r 0).map .consL
  | n + 1, 0, m + 1 => (wordList n 0 m).map .consR
  | n + 1, r + 1, m + 1 => (wordList n r (m + 1)).map .consL ++ (wordList n (r + 1) m).map .consR

private lemma wordList_nodup : ∀ n r m, (wordList n r m).Nodup
  | 0, 0, 0 => List.nodup_singleton _
  | 0, _ + 1, _ => List.nodup_nil
  | 0, 0, _ + 1 => List.nodup_nil
  | _ + 1, 0, 0 => List.nodup_nil
  | n + 1, r + 1, 0 => (wordList_nodup n r 0).map (fun _ _ h => by cases h; rfl)
  | n + 1, 0, m + 1 => (wordList_nodup n 0 m).map (fun _ _ h => by cases h; rfl)
  | n + 1, r + 1, m + 1 => by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact (wordList_nodup n r (m + 1)).map (fun _ _ h => by cases h; rfl)
    · exact (wordList_nodup n (r + 1) m).map (fun _ _ h => by cases h; rfl)
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩
      rcases hy with ⟨_, _, rfl⟩
      cases hxy

private lemma mem_wordList : ∀ {n r m} (w : Word n r m), w ∈ wordList n r m
  | 0, 0, 0, .nil => by simp [wordList]
  | n + 1, r + 1, 0, .consL w => by
    simp only [wordList, List.mem_map]; exact ⟨w, mem_wordList w, rfl⟩
  | n + 1, 0, m + 1, .consR w => by
    simp only [wordList, List.mem_map]; exact ⟨w, mem_wordList w, rfl⟩
  | n + 1, r + 1, m + 1, .consL w => by
    simp only [wordList, List.mem_append, List.mem_map]
    left; exact ⟨w, mem_wordList w, rfl⟩
  | n + 1, r + 1, m + 1, .consR w => by
    simp only [wordList, List.mem_append, List.mem_map]
    right; exact ⟨w, mem_wordList w, rfl⟩

private lemma wordList_length : ∀ n r m, r + m = n → (wordList n r m).length = n.choose r
  | 0, 0, 0, _ => rfl
  | 0, r + 1, _, h => by omega
  | 0, 0, m + 1, h => by omega
  | n + 1, 0, 0, h => by omega
  | n + 1, r + 1, 0, h => by
    have hr : r = n := by omega
    subst hr
    simp [wordList, wordList_length r r 0 (by omega)]
  | n + 1, 0, m + 1, h => by
    have hm : m = n := by omega
    subst hm
    simp [wordList, wordList_length m 0 m (by omega)]
  | n + 1, r + 1, m + 1, h => by
    simp only [wordList, List.length_append, List.length_map]
    rw [wordList_length n r (m + 1) (by omega), wordList_length n (r + 1) m (by omega),
      Nat.choose_succ_succ, add_comm]

private instance wordFintype (n r m : ℕ) : Fintype (Word n r m) :=
  ⟨⟨wordList n r m, wordList_nodup n r m⟩, fun w => mem_wordList w⟩

private lemma card_word {n r m : ℕ} (h : r + m = n) :
    Fintype.card (Word n r m) = n.choose r :=
  wordList_length n r m h

/-! ## Step 3: Recursive projections `proj0`, `proj1`, `proj2` on `kronPow` -/

section WordProjections

variable {K : Type u} [Field K]
variable {V0 V1₁ V2₁ V1₂ V2₂ : Type u}
  [AddCommGroup V0] [Module K V0] [Module.Finite K V0]
  [AddCommGroup V1₁] [Module K V1₁] [Module.Finite K V1₁]
  [AddCommGroup V2₁] [Module K V2₁] [Module.Finite K V2₁]
  [AddCommGroup V1₂] [Module K V1₂] [Module.Finite K V1₂]
  [AddCommGroup V2₂] [Module K V2₂] [Module.Finite K V2₂]

private noncomputable abbrev T1 (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁)) : TensorObj K 3 :=
  mkObj K V0 V1₁ V2₁ t₁

private noncomputable abbrev T2 (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) : TensorObj K 3 :=
  mkObj K V0 V1₂ V2₂ t₂

private noncomputable abbrev Tsum
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) : TensorObj K 3 :=
  shared0Add t₁ t₂

/-- Mode `0` factor-permutation isomorphism for a word `w : Word n r m`:
`(kronPow (Tsum t₁ t₂) n).V 0 ≃ₗ[K] (kronPow (T1 t₁) r).V 0 ⊗ (kronPow (T2 t₂) m).V 0`. -/
private noncomputable def proj0
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) :
    {n r m : ℕ} → Word n r m →
      (TensorObj.kronPow (Tsum t₁ t₂) n).V 0 ≃ₗ[K]
      ((TensorObj.kronPow (T1 t₁) r).V 0 ⊗[K] (TensorObj.kronPow (T2 t₂) m).V 0)
  | _, _, _, .nil => (TensorProduct.lid K K).symm
  | _, _, _, .consL w =>
      (TensorProduct.congr (LinearEquiv.refl K V0) (proj0 t₁ t₂ w)).trans
        (TensorProduct.assoc K V0 _ _).symm
  | _, _, _, .consR w =>
      (TensorProduct.congr (LinearEquiv.refl K V0) (proj0 t₁ t₂ w)).trans
        (TensorProduct.leftComm K V0 _ _)

/-- Mode `1` projection for a word `w : Word n r m`. -/
private noncomputable def proj1
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) :
    {n r m : ℕ} → Word n r m →
      (TensorObj.kronPow (Tsum t₁ t₂) n).V 1 →ₗ[K]
      ((TensorObj.kronPow (T1 t₁) r).V 1 ⊗[K] (TensorObj.kronPow (T2 t₂) m).V 1)
  | _, _, _, .nil => (TensorProduct.lid K K).symm.toLinearMap
  | _, _, _, .consL w =>
      (TensorProduct.assoc K V1₁ _ _).symm.toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.fst K V1₁ V1₂) (proj1 t₁ t₂ w)
  | _, _, _, .consR w =>
      (TensorProduct.leftComm K V1₂ _ _).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.snd K V1₁ V1₂) (proj1 t₁ t₂ w)

/-- Mode `2` projection for a word `w : Word n r m`. -/
private noncomputable def proj2
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) :
    {n r m : ℕ} → Word n r m →
      (TensorObj.kronPow (Tsum t₁ t₂) n).V 2 →ₗ[K]
      ((TensorObj.kronPow (T1 t₁) r).V 2 ⊗[K] (TensorObj.kronPow (T2 t₂) m).V 2)
  | _, _, _, .nil => (TensorProduct.lid K K).symm.toLinearMap
  | _, _, _, .consL w =>
      (TensorProduct.assoc K V2₁ _ _).symm.toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.fst K V2₁ V2₂) (proj2 t₁ t₂ w)
  | _, _, _, .consR w =>
      (TensorProduct.leftComm K V2₂ _ _).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.snd K V2₁ V2₂) (proj2 t₁ t₂ w)

private theorem interchange_tprod_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

private theorem map_interchange_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V₁ V₂ V₃ V₄ : ι → Type u}
    [∀ i, AddCommGroup (V₁ i)] [∀ i, Module K (V₁ i)]
    [∀ i, AddCommGroup (V₂ i)] [∀ i, Module K (V₂ i)]
    [∀ i, AddCommGroup (V₃ i)] [∀ i, Module K (V₃ i)]
    [∀ i, AddCommGroup (V₄ i)] [∀ i, Module K (V₄ i)]
    (f : ∀ i, V₁ i →ₗ[K] V₃ i) (g : ∀ i, V₂ i →ₗ[K] V₄ i)
    (t₁ : PiTensorProduct K V₁) (t₂ : PiTensorProduct K V₂) :
    PiTensorProduct.map (fun i => TensorProduct.map (f i) (g i)) (MME.interchange t₁ t₂) =
    MME.interchange (PiTensorProduct.map f t₁) (PiTensorProduct.map g t₂) := by
  induction t₁ using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    induction t₂ using PiTensorProduct.induction_on with
    | smul_tprod c' v' =>
      simp only [map_smul, LinearMap.smul_apply]
      rw [interchange_tprod_local, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
        PiTensorProduct.map_tprod, interchange_tprod_local]
      simp only [TensorProduct.map_tmul]
    | add x y ih1 ih2 => simp only [map_add, ih1, ih2]
  | add x y ih1 ih2 => simp only [map_add, LinearMap.add_apply, ih1, ih2]

private lemma interchange_assoc_symm
    {A B C : Fin 3 → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)]
    (a : PiTensorProduct K A) (b : PiTensorProduct K B) (c : PiTensorProduct K C) :
    PiTensorProduct.map (fun i => (TensorProduct.assoc K (A i) (B i) (C i)).symm.toLinearMap)
      (MME.interchange a (MME.interchange b c)) =
    MME.interchange (MME.interchange a b) c := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod ca va =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod cb vb =>
      induction c using PiTensorProduct.induction_on with
      | smul_tprod cc vc =>
        simp only [map_smul, LinearMap.smul_apply]
        rw [interchange_tprod_local, interchange_tprod_local, PiTensorProduct.map_tprod,
          interchange_tprod_local, interchange_tprod_local]
        rfl
      | add x y ihx ihy => simp only [map_add, ihx, ihy]
    | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy]
  | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy]

private lemma interchange_leftComm
    {A B C : Fin 3 → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)]
    (a : PiTensorProduct K A) (b : PiTensorProduct K B) (c : PiTensorProduct K C) :
    PiTensorProduct.map (fun i => (TensorProduct.leftComm K (A i) (B i) (C i)).toLinearMap)
      (MME.interchange a (MME.interchange b c)) =
    MME.interchange b (MME.interchange a c) := by
  induction a using PiTensorProduct.induction_on with
  | smul_tprod ca va =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod cb vb =>
      induction c using PiTensorProduct.induction_on with
      | smul_tprod cc vc =>
        simp only [map_smul, LinearMap.smul_apply]
        rw [interchange_tprod_local, interchange_tprod_local, PiTensorProduct.map_tprod,
          interchange_tprod_local, interchange_tprod_local, smul_comm cb ca]
        rfl
      | add x y ihx ihy => simp only [map_add, ihx, ihy]
    | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy]
  | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy]

/-- Bridge between `PiTensorProduct.map` on `(TensorObj.kronPow X (n + 1)).V` (with `TensorObj` instances)
and `PiTensorProduct.map` on `fun s => X.V s ⊗[K] (TensorObj.kronPow X n).V s` (with canonical `TensorProduct` instances). -/
private lemma map_kronPow_succ_eq {X : TensorObj K 3} {n : ℕ} {W : Fin 3 → Type u}
    [∀ s, AddCommGroup (W s)] [∀ s, Module K (W s)]
    (f : ∀ s : Fin 3, (TensorObj.kronPow X (n + 1)).V s →ₗ[K] W s) :
    PiTensorProduct.map f (TensorObj.kronPow X (n + 1)).t =
    PiTensorProduct.map (R := K) (s := fun s => X.V s ⊗[K] (TensorObj.kronPow X n).V s) (t := W)
      (fun s : Fin 3 => (f s : X.V s ⊗[K] (TensorObj.kronPow X n).V s →ₗ[K] W s))
      ((TensorObj.kronPow X (n + 1)).t :
        PiTensorProduct K (fun s => X.V s ⊗[K] (TensorObj.kronPow X n).V s)) := rfl

set_option maxHeartbeats 600000 in
/-- Key orthogonality & projection identity for `Word n r m`:
projecting `(shared0Add t₁ t₂)^⊗n` by `(proj0 w₁, proj1 w₁, proj2 w₂)` yields
`T₁^⊗r ⊗ T₂^⊗m` if `w₁ = w₂`, and `0` if `w₁ ≠ w₂`. -/
private lemma map_word_kronPow
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) :
    ∀ {n r m : ℕ} (w₁ w₂ : Word n r m),
      let maps : ∀ s : Fin 3,
          (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K]
          ((TensorObj.kronPow (T1 t₁) r).V s ⊗[K] (TensorObj.kronPow (T2 t₂) m).V s) :=
        fun s => match s with
          | ⟨0, _⟩ => (proj0 t₁ t₂ w₁).toLinearMap
          | ⟨1, _⟩ => proj1 t₁ t₂ w₁
          | ⟨2, _⟩ => proj2 t₁ t₂ w₂
      PiTensorProduct.map maps (TensorObj.kronPow (Tsum t₁ t₂) n).t =
        if w₁ = w₂ then
          MME.interchange (TensorObj.kronPow (T1 t₁) r).t (TensorObj.kronPow (T2 t₂) m).t
        else 0 := by
  intro n
  induction n with
  | zero =>
    intro r m w₁ w₂
    cases w₁; cases w₂
    dsimp only
    rw [if_pos rfl]
    change PiTensorProduct.map (R := K) (s := fun _ : Fin 3 => K) (t := fun _ : Fin 3 => K ⊗[K] K)
        (fun s : Fin 3 => match s with
          | ⟨0, _⟩ => (TensorProduct.lid K K).symm.toLinearMap
          | ⟨1, _⟩ => (TensorProduct.lid K K).symm.toLinearMap
          | ⟨2, _⟩ => (TensorProduct.lid K K).symm.toLinearMap)
        (tprod K (fun _ : Fin 3 => (1 : K))) =
      MME.interchange (tprod K (fun _ : Fin 3 => (1 : K))) (tprod K (fun _ : Fin 3 => (1 : K)))
    rw [PiTensorProduct.map_tprod, interchange_tprod_local]
    congr 1; funext s; match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  | succ n ih =>
    intro r m w₁ w₂
    -- Expand `(Tsum t₁ t₂)^(n+1) = interchange (map inc₁ t₁) rest + interchange (map inc₂ t₂) rest`.
    let inc₁ : ∀ s : Fin 3, (T1 t₁).V s →ₗ[K] (Tsum t₁ t₂).V s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.inl K V1₁ V1₂
        | ⟨2, _⟩ => LinearMap.inl K V2₁ V2₂
    let inc₂ : ∀ s : Fin 3, (T2 t₂).V s →ₗ[K] (Tsum t₁ t₂).V s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.inr K V1₁ V1₂
        | ⟨2, _⟩ => LinearMap.inr K V2₁ V2₂
    have hsplit :
        MME.interchange (Tsum t₁ t₂).t (TensorObj.kronPow (Tsum t₁ t₂) n).t =
        MME.interchange (PiTensorProduct.map inc₁ (t₁ : PiTensorProduct K (T1 t₁).V)) (TensorObj.kronPow (Tsum t₁ t₂) n).t +
        MME.interchange (PiTensorProduct.map inc₂ (t₂ : PiTensorProduct K (T2 t₂).V)) (TensorObj.kronPow (Tsum t₁ t₂) n).t := by
      show MME.interchange
        (PiTensorProduct.map inc₁ (t₁ : PiTensorProduct K (T1 t₁).V) +
          PiTensorProduct.map inc₂ (t₂ : PiTensorProduct K (T2 t₂).V))
        (TensorObj.kronPow (Tsum t₁ t₂) n).t = _
      rw [map_add, LinearMap.add_apply]
    cases w₁ with
    | consL u₁ =>
      cases w₂ with
      | consL u₂ =>
        -- Both `consL`: factor maps as `(assoc.symm) ∘ (fst_map ⊗ tail_map)`.
        let fstMap : ∀ s : Fin 3, (Tsum t₁ t₂).V s →ₗ[K] (T1 t₁).V s :=
          fun s => match s with
            | ⟨0, _⟩ => LinearMap.id
            | ⟨1, _⟩ => LinearMap.fst K V1₁ V1₂
            | ⟨2, _⟩ => LinearMap.fst K V2₁ V2₂
        let tailMap : ∀ s : Fin 3,
            (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K]
            ((TensorObj.kronPow (T1 t₁) _).V s ⊗[K] (TensorObj.kronPow (T2 t₂) _).V s) :=
          fun s => match s with
            | ⟨0, _⟩ => (proj0 t₁ t₂ u₁).toLinearMap
            | ⟨1, _⟩ => proj1 t₁ t₂ u₁
            | ⟨2, _⟩ => proj2 t₁ t₂ u₂
        let mapsSucc : ∀ s : Fin 3,
            (Tsum t₁ t₂).V s ⊗[K] (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K]
            (((T1 t₁).V s ⊗[K] (TensorObj.kronPow (T1 t₁) _).V s) ⊗[K] (TensorObj.kronPow (T2 t₂) m).V s) :=
          fun s => match s with
            | ⟨0, _⟩ => (proj0 t₁ t₂ (Word.consL u₁)).toLinearMap
            | ⟨1, _⟩ => proj1 t₁ t₂ (Word.consL u₁)
            | ⟨2, _⟩ => proj2 t₁ t₂ (Word.consL u₂)
        have hcomp : mapsSucc =
            (fun s : Fin 3 =>
              (TensorProduct.assoc K ((T1 t₁).V s) ((TensorObj.kronPow (T1 t₁) _).V s)
                ((TensorObj.kronPow (T2 t₂) m).V s)).symm.toLinearMap ∘ₗ
                TensorProduct.map (fstMap s) (tailMap s)) := by
          funext s; match s with
          | ⟨0, _⟩ => exact TensorProduct.ext' fun x y => by simp [mapsSucc, proj0, fstMap, tailMap]; rfl
          | ⟨1, _⟩ => simp [mapsSucc, proj1, fstMap, tailMap]; rfl
          | ⟨2, _⟩ => simp [mapsSucc, proj2, fstMap, tailMap]; rfl
        change PiTensorProduct.map mapsSucc
            (MME.interchange (Tsum t₁ t₂).t (TensorObj.kronPow (Tsum t₁ t₂) n).t) =
          if Word.consL u₁ = Word.consL u₂ then
            MME.interchange
              (MME.interchange (t₁ : PiTensorProduct K (T1 t₁).V) (TensorObj.kronPow (T1 t₁) _).t)
              (TensorObj.kronPow (T2 t₂) m).t
          else 0
        rw [hcomp, PiTensorProduct.map_comp, LinearMap.comp_apply, hsplit, map_add,
          map_interchange_local, map_interchange_local]
        have h11 : PiTensorProduct.map fstMap (PiTensorProduct.map inc₁ (t₁ : PiTensorProduct K (T1 t₁).V)) =
            (t₁ : PiTensorProduct K (T1 t₁).V) := by
          rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
          have : (fun s => fstMap s ∘ₗ inc₁ s) = fun _ => LinearMap.id := by
            funext s; match s with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => ext x; rfl
            | ⟨2, _⟩ => ext x; rfl
          rw [this, PiTensorProduct.map_id, LinearMap.id_apply]
        have h12 : PiTensorProduct.map fstMap (PiTensorProduct.map inc₂ (t₂ : PiTensorProduct K (T2 t₂).V)) = 0 := by
          rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
          have h0 : PiTensorProduct.map (fun s => fstMap s ∘ₗ inc₂ s) = 0 := by
            apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
            simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
            exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) (by rfl)
          rw [h0, LinearMap.zero_apply]
        rw [h11, h12, map_zero, LinearMap.zero_apply, add_zero]
        have hih := ih u₁ u₂
        dsimp only at hih
        rw [hih]
        by_cases heq : u₁ = u₂
        · subst heq
          simp only [↓reduceIte]
          exact interchange_assoc_symm (t₁ : PiTensorProduct K (T1 t₁).V)
            (TensorObj.kronPow (T1 t₁) _).t (TensorObj.kronPow (T2 t₂) _).t
        · have hne : Word.consL u₁ ≠ Word.consL u₂ := fun h => heq (by cases h; rfl)
          simp only [if_neg heq, if_neg hne, map_zero]
      | consR u₂ =>
        have hne : Word.consL u₁ ≠ Word.consR u₂ := fun h => by cases h
        let mapsSucc : ∀ s : Fin 3,
            (Tsum t₁ t₂).V s ⊗[K] (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K]
            ((TensorObj.kronPow (T1 t₁) (_ + 1)).V s ⊗[K] (TensorObj.kronPow (T2 t₂) (_ + 1)).V s) :=
          fun s => match s with
            | ⟨0, _⟩ => (proj0 t₁ t₂ (Word.consL u₁)).toLinearMap
            | ⟨1, _⟩ => proj1 t₁ t₂ (Word.consL u₁)
            | ⟨2, _⟩ => proj2 t₁ t₂ (Word.consR u₂)
        change PiTensorProduct.map mapsSucc
            (MME.interchange (Tsum t₁ t₂).t (TensorObj.kronPow (Tsum t₁ t₂) n).t) = _
        rw [if_neg hne, hsplit, map_add]
        have hkill1 : ∀ (a : PiTensorProduct K (T1 t₁).V)
            (b : PiTensorProduct K (TensorObj.kronPow (Tsum t₁ t₂) n).V),
            PiTensorProduct.map mapsSucc (MME.interchange (PiTensorProduct.map inc₁ a) b) = 0 := by
          intro a b
          induction a using PiTensorProduct.induction_on with
          | smul_tprod ca va =>
            induction b using PiTensorProduct.induction_on with
            | smul_tprod cb vb =>
              simp only [map_smul, LinearMap.smul_apply]
              rw [PiTensorProduct.map_tprod, interchange_tprod_local, PiTensorProduct.map_tprod]
              have h2 : mapsSucc 2 (inc₁ 2 (va 2) ⊗ₜ[K] vb 2) = 0 := by
                change (TensorProduct.leftComm K V2₂ _ _).toLinearMap
                  (TensorProduct.map (LinearMap.snd K V2₁ V2₂) (proj2 t₁ t₂ u₂)
                    (((va 2 : V2₁), (0 : V2₂)) ⊗ₜ[K] vb 2)) = 0
                rw [TensorProduct.map_tmul]
                change (TensorProduct.leftComm K V2₂ _ _).toLinearMap ((0 : V2₂) ⊗ₜ[K] _) = 0
                rw [TensorProduct.zero_tmul, map_zero]
              rw [MultilinearMap.map_coord_zero (tprod K) (2 : Fin 3) h2, smul_zero, smul_zero]
            | add x y ihx ihy => simp only [map_add, ihx, ihy, add_zero]
          | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy, add_zero]
        have hkill2 : ∀ (a : PiTensorProduct K (T2 t₂).V)
            (b : PiTensorProduct K (TensorObj.kronPow (Tsum t₁ t₂) n).V),
            PiTensorProduct.map mapsSucc (MME.interchange (PiTensorProduct.map inc₂ a) b) = 0 := by
          intro a b
          induction a using PiTensorProduct.induction_on with
          | smul_tprod ca va =>
            induction b using PiTensorProduct.induction_on with
            | smul_tprod cb vb =>
              simp only [map_smul, LinearMap.smul_apply]
              rw [PiTensorProduct.map_tprod, interchange_tprod_local, PiTensorProduct.map_tprod]
              have h1 : mapsSucc 1 (inc₂ 1 (va 1) ⊗ₜ[K] vb 1) = 0 := by
                change (TensorProduct.assoc K V1₁ _ _).symm.toLinearMap
                  (TensorProduct.map (LinearMap.fst K V1₁ V1₂) (proj1 t₁ t₂ u₁)
                    (((0 : V1₁), (va 1 : V1₂)) ⊗ₜ[K] vb 1)) = 0
                rw [TensorProduct.map_tmul]
                change (TensorProduct.assoc K V1₁ _ _).symm.toLinearMap ((0 : V1₁) ⊗ₜ[K] _) = 0
                rw [TensorProduct.zero_tmul, map_zero]
              rw [MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) h1, smul_zero, smul_zero]
            | add x y ihx ihy => simp only [map_add, ihx, ihy, add_zero]
          | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy, add_zero]
        rw [hkill1, hkill2, add_zero]
    | consR u₁ =>
      cases w₂ with
      | consL u₂ =>
        have hne : Word.consR u₁ ≠ Word.consL u₂ := fun h => by cases h
        let mapsSucc : ∀ s : Fin 3,
            (Tsum t₁ t₂).V s ⊗[K] (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K]
            ((TensorObj.kronPow (T1 t₁) (_ + 1)).V s ⊗[K] (TensorObj.kronPow (T2 t₂) (_ + 1)).V s) :=
          fun s => match s with
            | ⟨0, _⟩ => (proj0 t₁ t₂ (Word.consR u₁)).toLinearMap
            | ⟨1, _⟩ => proj1 t₁ t₂ (Word.consR u₁)
            | ⟨2, _⟩ => proj2 t₁ t₂ (Word.consL u₂)
        change PiTensorProduct.map mapsSucc
            (MME.interchange (Tsum t₁ t₂).t (TensorObj.kronPow (Tsum t₁ t₂) n).t) = _
        rw [if_neg hne, hsplit, map_add]
        have hkill1 : ∀ (a : PiTensorProduct K (T1 t₁).V)
            (b : PiTensorProduct K (TensorObj.kronPow (Tsum t₁ t₂) n).V),
            PiTensorProduct.map mapsSucc (MME.interchange (PiTensorProduct.map inc₁ a) b) = 0 := by
          intro a b
          induction a using PiTensorProduct.induction_on with
          | smul_tprod ca va =>
            induction b using PiTensorProduct.induction_on with
            | smul_tprod cb vb =>
              simp only [map_smul, LinearMap.smul_apply]
              rw [PiTensorProduct.map_tprod, interchange_tprod_local, PiTensorProduct.map_tprod]
              have h1 : mapsSucc 1 (inc₁ 1 (va 1) ⊗ₜ[K] vb 1) = 0 := by
                change (TensorProduct.leftComm K V1₂ _ _).toLinearMap
                  (TensorProduct.map (LinearMap.snd K V1₁ V1₂) (proj1 t₁ t₂ u₁)
                    (((va 1 : V1₁), (0 : V1₂)) ⊗ₜ[K] vb 1)) = 0
                rw [TensorProduct.map_tmul]
                change (TensorProduct.leftComm K V1₂ _ _).toLinearMap ((0 : V1₂) ⊗ₜ[K] _) = 0
                rw [TensorProduct.zero_tmul, map_zero]
              rw [MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) h1, smul_zero, smul_zero]
            | add x y ihx ihy => simp only [map_add, ihx, ihy, add_zero]
          | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy, add_zero]
        have hkill2 : ∀ (a : PiTensorProduct K (T2 t₂).V)
            (b : PiTensorProduct K (TensorObj.kronPow (Tsum t₁ t₂) n).V),
            PiTensorProduct.map mapsSucc (MME.interchange (PiTensorProduct.map inc₂ a) b) = 0 := by
          intro a b
          induction a using PiTensorProduct.induction_on with
          | smul_tprod ca va =>
            induction b using PiTensorProduct.induction_on with
            | smul_tprod cb vb =>
              simp only [map_smul, LinearMap.smul_apply]
              rw [PiTensorProduct.map_tprod, interchange_tprod_local, PiTensorProduct.map_tprod]
              have h2 : mapsSucc 2 (inc₂ 2 (va 2) ⊗ₜ[K] vb 2) = 0 := by
                change (TensorProduct.assoc K V2₁ _ _).symm.toLinearMap
                  (TensorProduct.map (LinearMap.fst K V2₁ V2₂) (proj2 t₁ t₂ u₂)
                    (((0 : V2₁), (va 2 : V2₂)) ⊗ₜ[K] vb 2)) = 0
                rw [TensorProduct.map_tmul]
                change (TensorProduct.assoc K V2₁ _ _).symm.toLinearMap ((0 : V2₁) ⊗ₜ[K] _) = 0
                rw [TensorProduct.zero_tmul, map_zero]
              rw [MultilinearMap.map_coord_zero (tprod K) (2 : Fin 3) h2, smul_zero, smul_zero]
            | add x y ihx ihy => simp only [map_add, ihx, ihy, add_zero]
          | add x y ihx ihy => simp only [map_add, LinearMap.add_apply, ihx, ihy, add_zero]
        rw [hkill1, hkill2, add_zero]
      | consR u₂ =>
        let sndMap : ∀ s : Fin 3, (Tsum t₁ t₂).V s →ₗ[K] (T2 t₂).V s :=
          fun s => match s with
            | ⟨0, _⟩ => LinearMap.id
            | ⟨1, _⟩ => LinearMap.snd K V1₁ V1₂
            | ⟨2, _⟩ => LinearMap.snd K V2₁ V2₂
        let tailMap : ∀ s : Fin 3,
            (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K]
            ((TensorObj.kronPow (T1 t₁) _).V s ⊗[K] (TensorObj.kronPow (T2 t₂) _).V s) :=
          fun s => match s with
            | ⟨0, _⟩ => (proj0 t₁ t₂ u₁).toLinearMap
            | ⟨1, _⟩ => proj1 t₁ t₂ u₁
            | ⟨2, _⟩ => proj2 t₁ t₂ u₂
        let mapsSucc : ∀ s : Fin 3,
            (Tsum t₁ t₂).V s ⊗[K] (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K]
            ((TensorObj.kronPow (T1 t₁) r).V s ⊗[K] ((T2 t₂).V s ⊗[K] (TensorObj.kronPow (T2 t₂) _).V s)) :=
          fun s => match s with
            | ⟨0, _⟩ => (proj0 t₁ t₂ (Word.consR u₁)).toLinearMap
            | ⟨1, _⟩ => proj1 t₁ t₂ (Word.consR u₁)
            | ⟨2, _⟩ => proj2 t₁ t₂ (Word.consR u₂)
        have hcomp : mapsSucc =
            (fun s : Fin 3 =>
              (TensorProduct.leftComm K ((T2 t₂).V s) ((TensorObj.kronPow (T1 t₁) r).V s)
                ((TensorObj.kronPow (T2 t₂) _).V s)).toLinearMap ∘ₗ
                TensorProduct.map (sndMap s) (tailMap s)) := by
          funext s; match s with
          | ⟨0, _⟩ => exact TensorProduct.ext' fun x y => by simp [mapsSucc, proj0, sndMap, tailMap]; rfl
          | ⟨1, _⟩ => simp [mapsSucc, proj1, sndMap, tailMap]; rfl
          | ⟨2, _⟩ => simp [mapsSucc, proj2, sndMap, tailMap]; rfl
        change PiTensorProduct.map mapsSucc
            (MME.interchange (Tsum t₁ t₂).t (TensorObj.kronPow (Tsum t₁ t₂) n).t) =
          if Word.consR u₁ = Word.consR u₂ then
            MME.interchange
              (TensorObj.kronPow (T1 t₁) r).t
              (MME.interchange (t₂ : PiTensorProduct K (T2 t₂).V) (TensorObj.kronPow (T2 t₂) _).t)
          else 0
        rw [hcomp, PiTensorProduct.map_comp, LinearMap.comp_apply, hsplit, map_add,
          map_interchange_local, map_interchange_local]
        have h21 : PiTensorProduct.map sndMap (PiTensorProduct.map inc₁ (t₁ : PiTensorProduct K (T1 t₁).V)) = 0 := by
          rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
          have h0 : PiTensorProduct.map (fun s => sndMap s ∘ₗ inc₁ s) = 0 := by
            apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
            simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
            exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) (by rfl)
          rw [h0, LinearMap.zero_apply]
        have h22 : PiTensorProduct.map sndMap (PiTensorProduct.map inc₂ (t₂ : PiTensorProduct K (T2 t₂).V)) =
            (t₂ : PiTensorProduct K (T2 t₂).V) := by
          rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
          have : (fun s => sndMap s ∘ₗ inc₂ s) = fun _ => LinearMap.id := by
            funext s; match s with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => ext x; rfl
            | ⟨2, _⟩ => ext x; rfl
          rw [this, PiTensorProduct.map_id, LinearMap.id_apply]
        rw [h21, h22, map_zero, LinearMap.zero_apply, zero_add]
        have hih := ih u₁ u₂
        dsimp only at hih
        rw [hih]
        by_cases heq : u₁ = u₂
        · subst heq
          simp only [↓reduceIte]
          exact interchange_leftComm (t₂ : PiTensorProduct K (T2 t₂).V)
            (TensorObj.kronPow (T1 t₁) _).t (TensorObj.kronPow (T2 t₂) _).t
        · have hne : Word.consR u₁ ≠ Word.consR u₂ := fun h => heq (by cases h; rfl)
          rw [if_neg heq, if_neg hne, map_zero, map_zero]

/-! ## Step 4: Degeneration of `polyMulObj K M M ⊗ T'` to `diagObj M ⊗ MMObj 1 1 M ⊗ U` -/

private lemma toQ_kronPow (X : TensorObj K 3) :
    ∀ n : ℕ, TensorQ.toQ (TensorObj.kronPow X n) = (TensorQ.toQ X) ^ n
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ']
    show TensorQ.toQ X * TensorQ.toQ (TensorObj.kronPow X n) = _
    rw [toQ_kronPow X n]

set_option maxHeartbeats 800000 in
/-- Main spectral lower bound for a fixed word weight `(r, m)` with `r + m = n`:
`M^(1 + θ₃ φ) * φ(T₁)^r * φ(T₂)^m ≤ (2 * M) * φ(T)^n` where `M = n.choose r`. -/
private lemma weight_slice_bound [Infinite K]
    (φ : AsymptoticSpectrumPoint (TensorQ K 3) (tensorPreorder K))
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂))
    {n r m : ℕ} (hrm : r + m = n) :
    let M : ℕ := n.choose r
    (M : ℝ) * (M : ℝ) ^ ((mmTensorData K).θ₃ φ) *
      (φ (TensorQ.toQ (T1 t₁))) ^ r * (φ (TensorQ.toQ (T2 t₂))) ^ m ≤
    (2 * M : ℕ) * (φ (TensorQ.toQ (Tsum t₁ t₂))) ^ n := by
  intro M
  have hM_pos : 1 ≤ M := Nat.choose_pos (by omega : r ≤ n)
  let eW : Fin M ≃ Word n r m := (Fintype.equivFinOfCardEq (card_word hrm)).symm
  let U0 := (TensorObj.kronPow (T1 t₁) r).V 0 ⊗[K] (TensorObj.kronPow (T2 t₂) m).V 0
  let U1 := (TensorObj.kronPow (T1 t₁) r).V 1 ⊗[K] (TensorObj.kronPow (T2 t₂) m).V 1
  let U2 := (TensorObj.kronPow (T1 t₁) r).V 2 ⊗[K] (TensorObj.kronPow (T2 t₂) m).V 2
  let U_obj : TensorObj K 3 :=
    TensorObj.kron (TensorObj.kronPow (T1 t₁) r) (TensorObj.kronPow (T2 t₂) m)
  let U_V : Fin 3 → Type u := fun s =>
    (TensorObj.kronPow (T1 t₁) r).V s ⊗[K] (TensorObj.kronPow (T2 t₂) m).V s
  let U_t : PiTensorProduct K U_V :=
    MME.interchange (TensorObj.kronPow (T1 t₁) r).t (TensorObj.kronPow (T2 t₂) m).t
  let p1All : (TensorObj.kronPow (Tsum t₁ t₂) n).V 1 →ₗ[K] (Fin M → U1) :=
    LinearMap.pi fun w => proj1 t₁ t₂ (eW w)
  let p2All : (TensorObj.kronPow (Tsum t₁ t₂) n).V 2 →ₗ[K] (Fin M → U2) :=
    LinearMap.pi fun w => proj2 t₁ t₂ (eW w)
  let T'_V : Fin 3 → Type u :=
    mkSpaces ((TensorObj.kronPow (Tsum t₁ t₂) n).V 0) (Fin M → U1) (Fin M → U2)
  let projT' : ∀ s : Fin 3, (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K] T'_V s :=
    fun s => match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => p1All
      | ⟨2, _⟩ => p2All
  let T'_t : PiTensorProduct K T'_V :=
    PiTensorProduct.map projT' (TensorObj.kronPow (Tsum t₁ t₂) n).t
  let T'_obj : TensorObj K 3 :=
    mkObj K ((TensorObj.kronPow (Tsum t₁ t₂) n).V 0) (Fin M → U1) (Fin M → U2) T'_t
  have hT'_le : TensorObj.Restrict T'_obj (TensorObj.kronPow (Tsum t₁ t₂) n) :=
    ⟨projT', rfl⟩
  let insU (w : Fin M) : ∀ s : Fin 3, U_V s →ₗ[K] T'_V s := fun s =>
    match s with
    | ⟨0, _⟩ => (proj0 t₁ t₂ (eW w)).symm.toLinearMap
    | ⟨1, _⟩ => LinearMap.single K (fun _ : Fin M => U1) w
    | ⟨2, _⟩ => LinearMap.single K (fun _ : Fin M => U2) w
  have hT'_decomp : T'_t = ∑ w : Fin M, PiTensorProduct.map (insU w) U_t := by
    have hid1 : (LinearMap.id : (Fin M → U1) →ₗ[K] (Fin M → U1)) =
        ∑ w₁ : Fin M, LinearMap.single K (fun _ : Fin M => U1) w₁ ∘ₗ LinearMap.proj w₁ := by
      ext f w; simp [LinearMap.single_apply, Pi.single_apply]
    have hid2 : (LinearMap.id : (Fin M → U2) →ₗ[K] (Fin M → U2)) =
        ∑ w₂ : Fin M, LinearMap.single K (fun _ : Fin M => U2) w₂ ∘ₗ LinearMap.proj w₂ := by
      ext f w; simp [LinearMap.single_apply, Pi.single_apply]
    let projM (w₁ w₂ : Fin M) : ∀ s : Fin 3, T'_V s →ₗ[K] T'_V s := fun s =>
      match s with
      | ⟨0, _⟩ => LinearMap.id
      | ⟨1, _⟩ => LinearMap.single K (fun _ : Fin M => U1) w₁ ∘ₗ LinearMap.proj w₁
      | ⟨2, _⟩ => LinearMap.single K (fun _ : Fin M => U2) w₂ ∘ₗ LinearMap.proj w₂
    have hexp : T'_t = ∑ w₁ : Fin M, ∑ w₂ : Fin M, PiTensorProduct.map (projM w₁ w₂) T'_t := by
      have h1 : ∀ z : PiTensorProduct K T'_V,
          z = ∑ w₁ : Fin M, ∑ w₂ : Fin M, PiTensorProduct.map (projM w₁ w₂) z := by
        intro z
        induction z using PiTensorProduct.induction_on with
        | smul_tprod c v =>
          simp only [map_smul, PiTensorProduct.map_tprod]
          have hinner : ∀ w₁ : Fin M,
              (∑ w₂ : Fin M, c • tprod K (fun s : Fin 3 => projM w₁ w₂ s (v s))) =
              c • ∑ w₂ : Fin M, tprod K (fun s : Fin 3 => projM w₁ w₂ s (v s)) :=
            fun _ => (Finset.smul_sum ..).symm
          simp_rw [hinner, ← Finset.smul_sum]
          congr 1
          have hsum2 : ∀ w₁ : Fin M,
              (∑ w₂ : Fin M, tprod K (fun s : Fin 3 => projM w₁ w₂ s (v s))) =
              tprod K (Function.update v 1 ((LinearMap.single K (fun _ : Fin M => U1) w₁) (v 1 w₁))) := by
            intro w₁
            let base := Function.update v 1 ((LinearMap.single K (fun _ : Fin M => U1) w₁) (v 1 w₁))
            have hbase : base = Function.update base 2
                (∑ w₂ : Fin M, (LinearMap.single K (fun _ : Fin M => U2) w₂) (v 2 w₂)) := by
              funext s; fin_cases s
              · simp [base]
              · simp [base]
              · have := LinearMap.congr_fun hid2 (v 2)
                simpa [base, LinearMap.sum_apply] using this
            change _ = tprod K base
            conv_rhs => rw [hbase]
            rw [MultilinearMap.map_update_sum]
            refine Finset.sum_congr rfl fun w₂ _ => ?_
            congr 1; funext s; fin_cases s <;> simp [base, projM] <;> rfl
          simp_rw [hsum2]
          have hv1 : v = Function.update v 1
              (∑ w₁ : Fin M, (LinearMap.single K (fun _ : Fin M => U1) w₁) (v 1 w₁)) := by
            funext s; fin_cases s
            · simp
            · have := LinearMap.congr_fun hid1 (v 1)
              simpa [LinearMap.sum_apply] using this
            · simp
          conv_lhs => rw [hv1]
          rw [MultilinearMap.map_update_sum]
        | add x y ihx ihy =>
          simp only [map_add, Finset.sum_add_distrib]
          rw [← ihx, ← ihy]
      exact h1 T'_t
    rw [hexp]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_eq_single w₁]
    · let wmap1 : ∀ s : Fin 3, (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K] U_V s := fun s =>
        match s with
        | ⟨0, _⟩ => (proj0 t₁ t₂ (eW w₁)).toLinearMap
        | ⟨1, _⟩ => proj1 t₁ t₂ (eW w₁)
        | ⟨2, _⟩ => proj2 t₁ t₂ (eW w₁)
      have hfactor : (fun s : Fin 3 => projM w₁ w₁ s ∘ₗ projT' s) = fun s : Fin 3 => insU w₁ s ∘ₗ wmap1 s := by
        funext s; match s with
        | ⟨0, _⟩ => ext x; simp [projM, insU, projT', wmap1]
        | ⟨1, _⟩ => ext x; rfl
        | ⟨2, _⟩ => ext x; rfl
      show PiTensorProduct.map (projM w₁ w₁) (PiTensorProduct.map projT' (TensorObj.kronPow (Tsum t₁ t₂) n).t) = _
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, hfactor,
        PiTensorProduct.map_comp, LinearMap.comp_apply]
      have hw := map_word_kronPow t₁ t₂ (eW w₁) (eW w₁)
      dsimp only at hw
      simp only [↓reduceIte] at hw
      exact congrArg (PiTensorProduct.map (insU w₁)) hw
    · intro w₂ _ hwne
      let ins12 : ∀ s : Fin 3, U_V s →ₗ[K] T'_V s := fun s =>
        match s with
        | ⟨0, _⟩ => (proj0 t₁ t₂ (eW w₁)).symm.toLinearMap
        | ⟨1, _⟩ => LinearMap.single K (fun _ : Fin M => U1) w₁
        | ⟨2, _⟩ => LinearMap.single K (fun _ : Fin M => U2) w₂
      let wmap12 : ∀ s : Fin 3, (TensorObj.kronPow (Tsum t₁ t₂) n).V s →ₗ[K] U_V s := fun s =>
        match s with
        | ⟨0, _⟩ => (proj0 t₁ t₂ (eW w₁)).toLinearMap
        | ⟨1, _⟩ => proj1 t₁ t₂ (eW w₁)
        | ⟨2, _⟩ => proj2 t₁ t₂ (eW w₂)
      have hfactor : (fun s : Fin 3 => projM w₁ w₂ s ∘ₗ projT' s) = fun s : Fin 3 => ins12 s ∘ₗ wmap12 s := by
        funext s; match s with
        | ⟨0, _⟩ => ext x; simp [projM, ins12, projT', wmap12]
        | ⟨1, _⟩ => ext x; rfl
        | ⟨2, _⟩ => ext x; rfl
      show PiTensorProduct.map (projM w₁ w₂) (PiTensorProduct.map projT' (TensorObj.kronPow (Tsum t₁ t₂) n).t) = 0
      rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, hfactor,
        PiTensorProduct.map_comp, LinearMap.comp_apply]
      have hw := map_word_kronPow t₁ t₂ (eW w₁) (eW w₂)
      dsimp only at hw
      have heW_ne : eW w₁ ≠ eW w₂ := fun h => hwne (eW.injective h).symm
      rw [if_neg heW_ne] at hw
      rw [hw, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Now work in `S_obj := polyMulObj K M M ⊗ T'_obj`, using canonical `mkSpaces`/`TensorProduct` spaces `S_V`!
  let S_obj : TensorObj K 3 := TensorObj.kron (polyMulObj K M M) T'_obj
  let polyV : Fin 3 → Type u := mkSpaces (Fin M → K) (Fin M → K) (Fin (M + M) → K)
  let S_V : Fin 3 → Type u := fun s => polyV s ⊗[K] T'_V s
  -- For each `i, j, w : Fin M`, define the term `term i j w : PiTensorProduct K S_V`
  let polyTerm (i j : Fin M) : PiTensorProduct K polyV :=
    tprod K (mkVec
      (Pi.single i (1 : K))
      (Pi.single j (1 : K))
      (Pi.single (⟨i.1 + j.1, by omega⟩ : Fin (M + M)) (1 : K)))
  let term (i j w : Fin M) : PiTensorProduct K S_V :=
    MME.interchange (polyTerm i j) (PiTensorProduct.map (insU w) U_t)
  have hS_decomp : (S_obj.t : PiTensorProduct K S_V) = ∑ i : Fin M, ∑ j : Fin M, ∑ w : Fin M, term i j w := by
    show MME.interchange (∑ i : Fin M, ∑ j : Fin M, polyTerm i j) T'_t = _
    rw [hT'_decomp]
    have h1 : ∀ u : PiTensorProduct K T'_V,
        MME.interchange (∑ i : Fin M, ∑ j : Fin M, polyTerm i j) u =
        ∑ i : Fin M, ∑ j : Fin M, MME.interchange (polyTerm i j) u := by
      intro u
      have ha : MME.interchange (V := polyV) (W := T'_V)
          (∑ i : Fin M, ∑ j : Fin M, polyTerm i j) =
          ∑ i : Fin M, ∑ j : Fin M, MME.interchange (V := polyV) (W := T'_V) (polyTerm i j) := by
        simp only [map_sum]
      rw [ha, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.sum_apply]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => map_sum ..
  -- Define polynomial degeneration coefficients `C : Fin (M * M + 1) → PiTensorProduct K S_V`
  -- grouping `(i, j, w)` by exponent `((i : ℤ) - (w : ℤ))^2 ∈ {0, ..., M * M}`!
  let expVal (i w : Fin M) : ℕ := ((i.1 : ℤ) - (w.1 : ℤ)).natAbs ^ 2
  have hexp_lt : ∀ i w : Fin M, expVal i w < M * M + 1 := by
    intro i w
    have h1 : ((i.1 : ℤ) - (w.1 : ℤ)).natAbs ≤ M := by omega
    have h2 : expVal i w ≤ M * M := by
      simp only [expVal, sq]
      exact Nat.mul_le_mul h1 h1
    omega
  let C : Fin (M * M + 1) → PiTensorProduct K S_V := fun k =>
    ∑ i : Fin M, ∑ j : Fin M, ∑ w : Fin M, if expVal i w = k.1 then term i j w else 0
  -- For every nonzero `ε : K`, `∑ k, ε^k • C k` restricts to `S_obj` via diagonal `ε`-scaling!
  have hdegen : ∀ ε : K, ε ≠ 0 →
      φ (TensorQ.toQ ⟨S_V, ∑ k : Fin (M * M + 1), ε ^ (k : ℕ) • C k⟩) ≤
        φ (TensorQ.toQ S_obj) := by
    intro ε hε
    let scale0 : (Fin M → K) →ₗ[K] (Fin M → K) :=
      { toFun := fun v i => ε ^ (i.1 ^ 2) * v i
        map_add' := fun x y => by ext i; simp [mul_add]
        map_smul' := fun c x => by ext i; simp; ring }
    let scale1 : ((Fin M → K) ⊗[K] (Fin M → U1)) →ₗ[K] ((Fin M → K) ⊗[K] (Fin M → U1)) :=
      ∑ j : Fin M, ∑ w : Fin M,
        (ε ^ (w.1 ^ 2 + 2 * w.1 * j.1)) •
          TensorProduct.map
            (LinearMap.single K (fun _ : Fin M => K) j ∘ₗ LinearMap.proj j)
            (LinearMap.single K (fun _ : Fin M => U1) w ∘ₗ LinearMap.proj w)
    let scale2 : ((Fin (M + M) → K) ⊗[K] (Fin M → U2)) →ₗ[K] ((Fin (M + M) → K) ⊗[K] (Fin M → U2)) :=
      ∑ ℓ : Fin (M + M), ∑ w : Fin M,
        ((ε⁻¹) ^ (2 * w.1 * ℓ.1)) •
          TensorProduct.map
            (LinearMap.single K (fun _ : Fin (M + M) => K) ℓ ∘ₗ LinearMap.proj ℓ)
            (LinearMap.single K (fun _ : Fin M => U2) w ∘ₗ LinearMap.proj w)
    let fε : ∀ s : Fin 3, S_V s →ₗ[K] S_V s := fun s =>
      match s with
      | ⟨0, _⟩ => TensorProduct.map scale0 LinearMap.id
      | ⟨1, _⟩ => scale1
      | ⟨2, _⟩ => scale2
    have hfε_term : ∀ i j w : Fin M,
        PiTensorProduct.map fε (term i j w) = ε ^ (expVal i w) • term i j w := by
      intro i j w
      have hterm_smul : ∀ (u : PiTensorProduct K U_V),
          PiTensorProduct.map fε (MME.interchange (polyTerm i j) (PiTensorProduct.map (insU w) u)) =
            ε ^ (expVal i w) • MME.interchange (polyTerm i j) (PiTensorProduct.map (insU w) u) := by
        intro u
        induction u using PiTensorProduct.induction_on with
        | smul_tprod cu vu =>
          simp only [map_smul]
          dsimp only [polyTerm]
          rw [PiTensorProduct.map_tprod, interchange_tprod_local, PiTensorProduct.map_tprod,
            smul_comm (ε ^ expVal i w) cu]
          congr 1
          have h0 : fε 0 (Pi.single i (1 : K) ⊗ₜ[K] (insU w 0) (vu 0)) =
              ε ^ (i.1 ^ 2) • (Pi.single i (1 : K) ⊗ₜ[K] (insU w 0) (vu 0)) := by
            have hsc : scale0 (Pi.single i (1 : K)) = ε ^ (i.1 ^ 2) • (Pi.single i (1 : K)) := by
              ext x; simp [scale0, Pi.single_apply]
              split_ifs with h <;> simp [h]
            simp only [fε]
            erw [TensorProduct.map_tmul]
            rw [LinearMap.id_apply, hsc]
            exact TensorProduct.smul_tmul' (ε ^ (i.1 ^ 2)) (Pi.single i (1 : K) : Fin M → K) ((insU w 0) (vu 0))
          have h1 : fε 1 (Pi.single j (1 : K) ⊗ₜ[K] (insU w 1) (vu 1)) =
              ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) • (Pi.single j (1 : K) ⊗ₜ[K] (insU w 1) (vu 1)) := by
            simp only [fε, scale1, LinearMap.sum_apply]
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single w]
              · erw [LinearMap.smul_apply, TensorProduct.map_tmul]
                change ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) •
                    ((Pi.single j ((Pi.single j (1 : K) : Fin M → K) j) : Fin M → K) ⊗ₜ[K]
                      (Pi.single w ((Pi.single w (vu 1) : Fin M → U1) w) : Fin M → U1)) = _
                rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
              · intro w' _ hw'
                erw [LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.comp_apply]
                have h0w : (LinearMap.proj (R := K) (φ := fun _ : Fin M => U1) w') (insU w 1 (vu 1)) = 0 := by
                  change (Pi.single w (vu 1) : Fin M → U1) w' = 0
                  simp [hw']
                erw [h0w, map_zero, TensorProduct.tmul_zero, smul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j' _ hj'
              refine Finset.sum_eq_zero fun w' _ => ?_
              erw [LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.comp_apply]
              have h0j : (LinearMap.proj (R := K) (φ := fun _ : Fin M => K) j') (Pi.single j (1 : K) : Fin M → K) = 0 := by
                simp [hj']
              rw [h0j, map_zero, TensorProduct.zero_tmul, smul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          let ℓij : Fin (M + M) := ⟨i.1 + j.1, by omega⟩
          have h2 : fε 2 (Pi.single ℓij (1 : K) ⊗ₜ[K] (insU w 2) (vu 2)) =
              (ε⁻¹) ^ (2 * w.1 * ℓij.1) • (Pi.single ℓij (1 : K) ⊗ₜ[K] (insU w 2) (vu 2)) := by
            simp only [fε, scale2, LinearMap.sum_apply]
            rw [Finset.sum_eq_single ℓij]
            · rw [Finset.sum_eq_single w]
              · erw [LinearMap.smul_apply, TensorProduct.map_tmul]
                change (ε⁻¹) ^ (2 * w.1 * ℓij.1) •
                    ((Pi.single ℓij ((Pi.single ℓij (1 : K) : Fin (M + M) → K) ℓij) : Fin (M + M) → K) ⊗ₜ[K]
                      (Pi.single w ((Pi.single w (vu 2) : Fin M → U2) w) : Fin M → U2)) = _
                rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
              · intro w' _ hw'
                erw [LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.comp_apply]
                have h0w : (LinearMap.proj (R := K) (φ := fun _ : Fin M => U2) w') (insU w 2 (vu 2)) = 0 := by
                  change (Pi.single w (vu 2) : Fin M → U2) w' = 0
                  simp [hw']
                erw [h0w, map_zero, TensorProduct.tmul_zero, smul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro ℓ' _ hℓ'
              refine Finset.sum_eq_zero fun w' _ => ?_
              erw [LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.comp_apply]
              have h0ℓ : (LinearMap.proj (R := K) (φ := fun _ : Fin (M + M) => K) ℓ')
                  (Pi.single ℓij (1 : K) : Fin (M + M) → K) = 0 := by
                simp [hℓ']
              rw [h0ℓ, map_zero, TensorProduct.zero_tmul, smul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          -- Pull out the three scalars `ε^(i^2)`, `ε^(w^2 + 2wj)`, `(ε⁻¹)^(2w(i+j))`!
          let g : ∀ s : Fin 3, S_V s := fun s =>
            (match s with
              | ⟨0, _⟩ => Pi.single i (1 : K)
              | ⟨1, _⟩ => Pi.single j (1 : K)
              | ⟨2, _⟩ => Pi.single ℓij (1 : K) : polyV s) ⊗ₜ[K] (insU w s (vu s))
          have hstep : (fun s : Fin 3 => fε s (g s)) =
              Function.update (Function.update (Function.update g 0 (ε ^ (i.1 ^ 2) • g 0))
                1 (ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) • g 1))
                2 ((ε⁻¹) ^ (2 * w.1 * ℓij.1) • g 2) := by
            funext s; fin_cases s
            · simpa [g] using h0
            · simpa [g] using h1
            · simpa [g] using h2
          change tprod K (fun s => fε s (g s)) = ε ^ (expVal i w) • tprod K g
          have hu2 : Function.update (Function.update (Function.update g 0 (ε ^ (i.1 ^ 2) • g 0))
                1 (ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) • g 1))
                2 ((ε⁻¹) ^ (2 * w.1 * ℓij.1) • g 2) =
              Function.update (Function.update (Function.update g 0 (ε ^ (i.1 ^ 2) • g 0))
                1 (ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) • g 1))
                2 ((ε⁻¹) ^ (2 * w.1 * ℓij.1) •
                  (Function.update (Function.update g 0 (ε ^ (i.1 ^ 2) • g 0))
                    1 (ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) • g 1)) 2) := by simp
          rw [hstep, hu2, MultilinearMap.map_update_smul, Function.update_eq_self]
          have hu1 : Function.update (Function.update g 0 (ε ^ (i.1 ^ 2) • g 0)) 1
              (ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) • g 1) =
              Function.update (Function.update g 0 (ε ^ (i.1 ^ 2) • g 0)) 1
                (ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) • (Function.update g 0 (ε ^ (i.1 ^ 2) • g 0)) 1) := by
            simp
          rw [hu1, MultilinearMap.map_update_smul, Function.update_eq_self,
            MultilinearMap.map_update_smul, Function.update_eq_self, smul_smul, smul_smul]
          congr 1
          have hexp_eq : i.1 ^ 2 + (w.1 ^ 2 + 2 * w.1 * j.1) = expVal i w + 2 * w.1 * ℓij.1 := by
            have hnat : ((i.1 : ℤ) - (w.1 : ℤ)) ^ 2 = ((expVal i w : ℕ) : ℤ) := by
              simp only [expVal, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
            have hz : ((i.1 ^ 2 + (w.1 ^ 2 + 2 * w.1 * j.1) : ℕ) : ℤ) =
                ((expVal i w + 2 * w.1 * ℓij.1 : ℕ) : ℤ) := by
              push_cast [ℓij]
              linarith
            exact_mod_cast hz
          calc (ε⁻¹) ^ (2 * w.1 * ℓij.1) * ε ^ (w.1 ^ 2 + 2 * w.1 * j.1) * ε ^ (i.1 ^ 2)
              = (ε⁻¹) ^ (2 * w.1 * ℓij.1) * ε ^ (i.1 ^ 2 + (w.1 ^ 2 + 2 * w.1 * j.1)) := by
                  rw [pow_add]; ring
            _ = (ε⁻¹) ^ (2 * w.1 * ℓij.1) * (ε ^ (expVal i w) * ε ^ (2 * w.1 * ℓij.1)) := by
                  rw [hexp_eq, pow_add]
            _ = ε ^ (expVal i w) * ((ε⁻¹ * ε) ^ (2 * w.1 * ℓij.1)) := by
                  rw [mul_pow]; ring
            _ = ε ^ (expVal i w) := by
                  rw [inv_mul_cancel₀ hε, one_pow, mul_one]
        | add x y ihx ihy =>
          simp only [map_add, smul_add, ihx, ihy]
      exact hterm_smul U_t
    have hmap_eq : PiTensorProduct.map fε (S_obj.t : PiTensorProduct K S_V) =
        ∑ k : Fin (M * M + 1), ε ^ (k : ℕ) • C k := by
      rw [hS_decomp, map_sum]
      simp_rw [map_sum, hfε_term]
      symm
      have hRHS : (∑ k : Fin (M * M + 1), ε ^ (k : ℕ) • C k) =
          ∑ i : Fin M, ∑ j : Fin M, ∑ w : Fin M,
            ∑ k : Fin (M * M + 1), if expVal i w = k.1 then ε ^ (k : ℕ) • term i j w else 0 := by
        simp only [C, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      rw [hRHS]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun w _ => ?_
      let k₀ : Fin (M * M + 1) := ⟨expVal i w, hexp_lt i w⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]
      · intro k _ hk
        have hne : expVal i w ≠ k.1 := fun h => hk (Fin.ext h.symm)
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact φ.monotone' ((tensorPreorder_le_toQ _ _).mpr ⟨fε, hmap_eq⟩)
  -- Apply `SimpleOmega94.spectrum_poly_degeneration` to get `φ(C 0) ≤ φ(S_obj)`!
  have hC0_le : φ (TensorQ.toQ ⟨S_V, C 0⟩) ≤ φ (TensorQ.toQ S_obj) :=
    SimpleOmega94.spectrum_poly_degeneration φ S_V (M * M) C (φ (TensorQ.toQ S_obj)) hdegen
  -- Simplify `C 0 = ∑ w, ∑ j, term w j w`!
  have hC0_eq : C 0 = ∑ w : Fin M, ∑ j : Fin M, term w j w := by
    simp only [C, Fin.val_zero]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single w]
    · simp [expVal]
    · intro i _ hi
      have hne : expVal i w ≠ 0 := by
        simp only [expVal, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
          Int.natAbs_eq_zero]
        intro h
        exact hi (Fin.ext (by omega))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Now restrict `diagObj M ⊗ MMObj 1 1 M ⊗ U_obj` to `⟨S_V, C 0⟩`!
  let targetObj : TensorObj K 3 :=
    TensorObj.kron (TensorObj.kron (TensorObj.diagObj K 3 M) (MMObj K 1 1 M)) U_obj
  let MM_V : Fin 3 → Type u := mkSpaces (Fin 1 × Fin 1 → K) (Fin 1 × Fin M → K) (Fin M × Fin 1 → K)
  let Tgt_V : Fin 3 → Type u := fun s =>
    ((Fin M → K) ⊗[K] MM_V s) ⊗[K] U_V s
  have htarget_le : TensorObj.Restrict targetObj ⟨S_V, C 0⟩ := by
    let e00 : K →ₗ[K] (Fin 1 × Fin 1 → K) :=
      LinearMap.smulRight LinearMap.id (Pi.single ((0 : Fin 1), (0 : Fin 1)) (1 : K))
    let g0' : S_V 0 →ₗ[K] Tgt_V 0 :=
      ∑ w : Fin M,
        TensorProduct.map
          (TensorProduct.map
            (LinearMap.single K (fun _ : Fin M => K) w ∘ₗ LinearMap.proj w)
            e00 ∘ₗ (TensorProduct.rid K (Fin M → K)).symm.toLinearMap)
          (proj0 t₁ t₂ (eW w)).toLinearMap
    let e1j (j : Fin M) : K →ₗ[K] (Fin 1 × Fin M → K) :=
      LinearMap.smulRight LinearMap.id (Pi.single ((0 : Fin 1), j) (1 : K))
    let g1' : S_V 1 →ₗ[K] Tgt_V 1 :=
      ∑ w : Fin M, ∑ j : Fin M,
        TensorProduct.map
          (TensorProduct.map
            (LinearMap.single K (fun _ : Fin M => K) w ∘ₗ LinearMap.proj j)
            (e1j j) ∘ₗ (TensorProduct.rid K (Fin M → K)).symm.toLinearMap)
          (LinearMap.proj w)
    let e2j (j : Fin M) : K →ₗ[K] (Fin M × Fin 1 → K) :=
      LinearMap.smulRight LinearMap.id (Pi.single (j, (0 : Fin 1)) (1 : K))
    let g2' : S_V 2 →ₗ[K] Tgt_V 2 :=
      ∑ w : Fin M, ∑ j : Fin M,
        TensorProduct.map
          (TensorProduct.map
            (LinearMap.single K (fun _ : Fin M => K) w ∘ₗ
              LinearMap.proj (⟨w.1 + j.1, by omega⟩ : Fin (M + M)))
            (e2j j) ∘ₗ (TensorProduct.rid K (Fin (M + M) → K)).symm.toLinearMap)
          (LinearMap.proj w)
    let g : ∀ s : Fin 3, S_V s →ₗ[K] Tgt_V s := fun s =>
      match s with
      | ⟨0, _⟩ => g0'
      | ⟨1, _⟩ => g1'
      | ⟨2, _⟩ => g2'
    let mmVec (j : Fin M) : ∀ s : Fin 3, MM_V s := fun s =>
      match s with
      | ⟨0, _⟩ => (Pi.single ((0 : Fin 1), (0 : Fin 1)) (1 : K) : Fin 1 × Fin 1 → K)
      | ⟨1, _⟩ => (Pi.single ((0 : Fin 1), j) (1 : K) : Fin 1 × Fin M → K)
      | ⟨2, _⟩ => (Pi.single (j, (0 : Fin 1)) (1 : K) : Fin M × Fin 1 → K)
    refine ⟨g, ?_⟩
    show PiTensorProduct.map g (C 0) = (targetObj.t : PiTensorProduct K Tgt_V)
    rw [hC0_eq, map_sum]
    simp_rw [map_sum]
    have hterm_g : ∀ w j : Fin M,
        PiTensorProduct.map g (term w j w) =
          MME.interchange
            (MME.interchange
              (tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K)))
              (tprod K (mmVec j)))
            U_t := by
      intro w j
      have hlin : ∀ u : PiTensorProduct K U_V,
          PiTensorProduct.map g (MME.interchange (polyTerm w j) (PiTensorProduct.map (insU w) u)) =
          MME.interchange
            (MME.interchange
              (tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K)))
              (tprod K (mmVec j))) u := by
        intro u
        induction u using PiTensorProduct.induction_on with
        | smul_tprod cu vu =>
          simp only [map_smul]
          dsimp only [polyTerm]
          rw [PiTensorProduct.map_tprod, interchange_tprod_local, PiTensorProduct.map_tprod,
            interchange_tprod_local, interchange_tprod_local]
          congr 2
          funext s
          match s with
          | ⟨0, _⟩ =>
            simp only [g, g0', mmVec, mkVec, LinearMap.sum_apply]
            rw [Finset.sum_eq_single w]
            · erw [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.rid_symm_apply,
                TensorProduct.map_tmul]
              simp only [e00, insU, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
                LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
              change (Pi.single w ((Pi.single w (1 : K) : Fin M → K) w) : Fin M → K) ⊗ₜ[K] _ ⊗ₜ[K] _ = _
              rw [Pi.single_eq_same]
            · intro w' _ hw'
              erw [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.rid_symm_apply,
                TensorProduct.map_tmul, LinearMap.comp_apply]
              have h0w : (LinearMap.proj (R := K) (φ := fun _ : Fin M => K) w') (Pi.single w (1 : K) : Fin M → K) = 0 := by
                simp [hw']
              rw [h0w, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
            · intro h; exact absurd (Finset.mem_univ _) h
          | ⟨1, _⟩ =>
            simp only [g, g1', mmVec, mkVec, LinearMap.sum_apply]
            rw [Finset.sum_eq_single w]
            · rw [Finset.sum_eq_single j]
              · erw [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.rid_symm_apply,
                  TensorProduct.map_tmul]
                simp only [e1j, insU, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
                change (Pi.single w ((Pi.single j (1 : K) : Fin M → K) j) : Fin M → K) ⊗ₜ[K] _ ⊗ₜ[K]
                  (Pi.single w (vu 1) : Fin M → U1) w = _
                rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
              · intro j' _ hj'
                erw [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.rid_symm_apply,
                  TensorProduct.map_tmul, LinearMap.comp_apply]
                have h0j : (LinearMap.proj (R := K) (φ := fun _ : Fin M => K) j') (Pi.single j (1 : K) : Fin M → K) = 0 := by
                  simp [hj']
                rw [h0j, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro w' _ hw'
              refine Finset.sum_eq_zero fun j' _ => ?_
              erw [TensorProduct.map_tmul]
              have h0w : (LinearMap.proj (R := K) (φ := fun _ : Fin M => U1) w') (insU w 1 (vu 1)) = 0 := by
                change (Pi.single w (vu 1) : Fin M → U1) w' = 0
                simp [hw']
              erw [h0w, TensorProduct.tmul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          | ⟨2, _⟩ =>
            simp only [g, g2', mmVec, mkVec, LinearMap.sum_apply]
            rw [Finset.sum_eq_single w]
            · rw [Finset.sum_eq_single j]
              · erw [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.rid_symm_apply,
                  TensorProduct.map_tmul]
                simp only [e2j, insU, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
                change (Pi.single w ((Pi.single (⟨w.1 + j.1, by omega⟩ : Fin (M + M)) (1 : K) : Fin (M + M) → K)
                  ⟨w.1 + j.1, by omega⟩) : Fin M → K) ⊗ₜ[K] _ ⊗ₜ[K] (Pi.single w (vu 2) : Fin M → U2) w = _
                rw [Pi.single_eq_same, Pi.single_eq_same]; rfl
              · intro j' _ hj'
                have hne : (⟨w.1 + j'.1, by omega⟩ : Fin (M + M)) ≠ ⟨w.1 + j.1, by omega⟩ := by
                  intro h; apply hj'; apply Fin.ext
                  have := congrArg Fin.val h; dsimp at this; omega
                erw [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.rid_symm_apply,
                  TensorProduct.map_tmul, LinearMap.comp_apply]
                have h0j : (LinearMap.proj (R := K) (φ := fun _ : Fin (M + M) => K) (⟨w.1 + j'.1, by omega⟩ : Fin (M + M)))
                    (Pi.single (⟨w.1 + j.1, by omega⟩ : Fin (M + M)) (1 : K) : Fin (M + M) → K) = 0 := by
                  simp [hne]
                rw [h0j, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro w' _ hw'
              refine Finset.sum_eq_zero fun j' _ => ?_
              erw [TensorProduct.map_tmul]
              have h0w : (LinearMap.proj (R := K) (φ := fun _ : Fin M => U2) w') (insU w 2 (vu 2)) = 0 := by
                change (Pi.single w (vu 2) : Fin M → U2) w' = 0
                simp [hw']
              erw [h0w, TensorProduct.tmul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
        | add x y ihx ihy =>
          simp only [map_add, ihx, ihy]
      exact hlin U_t
    simp_rw [hterm_g]
    -- Collapse `∑ w, ∑ j, interchange (interchange (diag w) (MM j)) U_t = targetObj.t`!
    have hMM_eq : ((MMObj K 1 1 M).t : PiTensorProduct K MM_V) = ∑ j : Fin M, tprod K (mmVec j) := by
      change (∑ i : Fin 1, ∑ j : Fin 1, ∑ k : Fin M,
        tprod K (fun s : Fin 3 => (match s with
          | ⟨0, _⟩ => (Pi.single (i, j) (1 : K) : Fin 1 × Fin 1 → K)
          | ⟨1, _⟩ => (Pi.single (j, k) (1 : K) : Fin 1 × Fin M → K)
          | ⟨2, _⟩ => (Pi.single (k, i) (1 : K) : Fin M × Fin 1 → K) : MM_V s))) =
        ∑ j : Fin M, tprod K (mmVec j)
      simp only [Fin.sum_univ_one]
      rfl
    have h1 : MME.interchange (V := fun _ : Fin 3 => Fin M → K) (W := MM_V)
        (∑ w : Fin M, tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K)))
        (∑ j : Fin M, tprod K (mmVec j)) =
        ∑ w : Fin M, ∑ j : Fin M,
          MME.interchange (V := fun _ : Fin 3 => Fin M → K) (W := MM_V)
            (tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K)))
            (tprod K (mmVec j)) := by
      have ha : MME.interchange (V := fun _ : Fin 3 => Fin M → K) (W := MM_V)
          (∑ w : Fin M, tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K))) =
          ∑ w : Fin M, MME.interchange (V := fun _ : Fin 3 => Fin M → K) (W := MM_V)
            (tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K))) := map_sum ..
      rw [ha, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun w _ => map_sum ..
    have h2 : MME.interchange (V := fun s => (Fin M → K) ⊗[K] MM_V s) (W := U_V)
        (∑ w : Fin M, ∑ j : Fin M,
          MME.interchange (tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K)))
            (tprod K (mmVec j))) =
        ∑ w : Fin M, ∑ j : Fin M,
          MME.interchange (V := fun s => (Fin M → K) ⊗[K] MM_V s) (W := U_V)
            (MME.interchange (tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K)))
              (tprod K (mmVec j))) := by
      simp only [map_sum]
    change _ = MME.interchange (V := fun s => (Fin M → K) ⊗[K] MM_V s) (W := U_V)
        (MME.interchange (V := fun _ : Fin 3 => Fin M → K) (W := MM_V)
          (∑ w : Fin M, tprod K (fun _ : Fin 3 => (Pi.single w (1 : K) : Fin M → K)))
          ((MMObj K 1 1 M).t : PiTensorProduct K MM_V)) U_t
    rw [hMM_eq, h1, h2, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [LinearMap.sum_apply]
  -- Now evaluate `φ` on `targetObj ≤ ⟨S_V, C 0⟩ ≤ S_obj = polyMulObj K M M ⊗ T'_obj ≤ diagObj (2*M) ⊗ T^⊗n`!
  have h1 : φ (TensorQ.toQ targetObj) ≤ φ (TensorQ.toQ ⟨S_V, C 0⟩) :=
    φ.monotone' ((tensorPreorder_le_toQ _ _).mpr htarget_le)
  have h2 : φ (TensorQ.toQ S_obj) ≤ ((2 * M : ℕ) : ℝ) * (φ (TensorQ.toQ (Tsum t₁ t₂))) ^ n := by
    have hmul : TensorQ.toQ S_obj = TensorQ.toQ (polyMulObj K M M) * TensorQ.toQ T'_obj := rfl
    rw [hmul, map_mul]
    have hpoly : φ (TensorQ.toQ (polyMulObj K M M)) ≤ ((2 * M : ℕ) : ℝ) := by
      have hr : TensorObj.Restrict (polyMulObj K M M) (TensorObj.diagObj K 3 (2 * M)) := by
        simpa [two_mul] using polyMulObj_restrict_diag (K := K) M M
      have hle := φ.monotone' ((tensorPreorder_le_toQ _ _).mpr hr)
      have hdiag : TensorQ.toQ (TensorObj.diagObj K 3 (2 * M)) = ((2 * M : ℕ) : TensorQ K 3) := rfl
      rw [hdiag, map_natCast] at hle
      exact hle
    have hT' : φ (TensorQ.toQ T'_obj) ≤ (φ (TensorQ.toQ (Tsum t₁ t₂))) ^ n := by
      have hle := φ.monotone' ((tensorPreorder_le_toQ _ _).mpr hT'_le)
      rwa [toQ_kronPow, map_pow] at hle
    have hnn1 : 0 ≤ φ (TensorQ.toQ (polyMulObj K M M)) := by
      rw [← map_zero φ]; exact φ.monotone' ((tensorPreorder K).zero_le _)
    have hnn2 : 0 ≤ φ (TensorQ.toQ T'_obj) := by
      rw [← map_zero φ]; exact φ.monotone' ((tensorPreorder K).zero_le _)
    exact mul_le_mul hpoly hT' hnn2 (by positivity)
  have htarget_eval : φ (TensorQ.toQ targetObj) =
      (M : ℝ) * (M : ℝ) ^ ((mmTensorData K).θ₃ φ) *
        (φ (TensorQ.toQ (T1 t₁))) ^ r * (φ (TensorQ.toQ (T2 t₂))) ^ m := by
    have hmul : TensorQ.toQ targetObj =
        TensorQ.toQ (TensorObj.diagObj K 3 M) * MMq K 1 1 M *
          (TensorQ.toQ (TensorObj.kronPow (T1 t₁) r) * TensorQ.toQ (TensorObj.kronPow (T2 t₂) m)) := rfl
    rw [hmul, map_mul, map_mul, map_mul, toQ_kronPow, toQ_kronPow, map_pow, map_pow]
    have hdiag : φ (TensorQ.toQ (TensorObj.diagObj K 3 M)) = (M : ℝ) := by
      change φ ((M : ℕ) : TensorQ K 3) = (M : ℝ)
      exact map_natCast φ M
    have hmm : φ (MMq K 1 1 M) = (M : ℝ) ^ ((mmTensorData K).θ₃ φ) := by
      have h := (mmTensorData K).MM_eval φ (n := 1) (m := 1) (p := M) (le_refl 1) (le_refl 1) hM_pos
      simpa [mmTensorData] using h
    rw [hdiag, hmm]
    ring
  rw [← htarget_eval]
  exact h1.trans (hC0_le.trans h2)

end WordProjections

/-- Extraction lemma: if `0 ≤ y`, `0 < C`, and `x ^ n ≤ C * (n + 1) * y ^ n` for all `n ≥ 1`,
then `x ≤ y`. -/
private lemma le_of_pow_le_const_mul_succ_mul_pow {x y C : ℝ}
    (hy : 0 ≤ y) (hC : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → x ^ n ≤ C * ((n + 1 : ℕ) : ℝ) * y ^ n) :
    x ≤ y := by
  by_contra hlt
  push Not at hlt
  by_cases hy0 : y = 0
  · have h1 := h 1 (le_refl 1)
    rw [hy0] at h1 hlt
    simp at h1
    linarith
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    set ε : ℝ := (x - y) / y
    have hε_pos : 0 < ε := div_pos (by linarith) hypos
    have h1ε : 1 + ε = x / y := by
      simp only [ε]; field_simp [ne_of_gt hypos]; ring
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 ((3 * C) / ε ^ 2))
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have : (1 : ℕ) < k := by exact_mod_cast this
      omega
    have hk_gt : (3 * C) / ε ^ 2 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hstep := h (2 * k) (by omega)
    have hyn_pos : 0 < y ^ (2 * k) := pow_pos hypos (2 * k)
    have hdiv : (1 + ε) ^ (2 * k) ≤ C * ((2 * k + 1 : ℕ) : ℝ) := by
      rw [h1ε, div_pow, div_le_iff₀ hyn_pos]
      exact hstep
    have hbern : 1 + (k : ℝ) * ε ≤ (1 + ε) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have hsq : ((k : ℝ) * ε) ^ 2 ≤ (1 + ε) ^ (2 * k) := by
      have hpos1 : 0 ≤ (k : ℝ) * ε := by positivity
      have hle1 : (k : ℝ) * ε ≤ (1 + ε) ^ k := by linarith
      calc ((k : ℝ) * ε) ^ 2
          ≤ ((1 + ε) ^ k) ^ 2 := by nlinarith
        _ = (1 + ε) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hbig : C * ((2 * k + 1 : ℕ) : ℝ) < ((k : ℝ) * ε) ^ 2 := by
      have hmul : 3 * C < (k : ℝ) * ε ^ 2 :=
        (div_lt_iff₀ (pow_pos hε_pos 2)).mp hk_gt
      have hlin : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by
        have hnat : 2 * k + 1 ≤ 3 * k := by omega
        exact_mod_cast hnat
      have h1 : C * ((2 * k + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (3 * C) := by
        have := mul_le_mul_of_nonneg_left hlin (le_of_lt hC)
        linarith
      have h2 : (k : ℝ) * (3 * C) < (k : ℝ) * ((k : ℝ) * ε ^ 2) :=
        mul_lt_mul_of_pos_left hmul hk_pos
      calc C * ((2 * k + 1 : ℕ) : ℝ)
          ≤ (k : ℝ) * (3 * C) := h1
        _ < (k : ℝ) * ((k : ℝ) * ε ^ 2) := h2
        _ = ((k : ℝ) * ε) ^ 2 := by ring
    linarith

end SimpleOmega94.SharedLegSum

open SimpleOmega94.SharedLegSum in
theorem solution {K : Type u} [Field K] [Infinite K]
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K 3) (MME.tensorPreorder K))
    (hθ₃ : 0 < (MME.mmTensorData K).θ₃ φ)
    {V0 V1₁ V2₁ V1₂ V2₂ : Type u}
    [AddCommGroup V0] [Module K V0] [Module.Finite K V0]
    [AddCommGroup V1₁] [Module K V1₁] [Module.Finite K V1₁]
    [AddCommGroup V2₁] [Module K V2₁] [Module.Finite K V2₁]
    [AddCommGroup V1₂] [Module K V1₂] [Module.Finite K V1₂]
    [AddCommGroup V2₂] [Module K V2₂] [Module.Finite K V2₂]
    (t₁ : PiTensorProduct K (mkSpaces V0 V1₁ V2₁))
    (t₂ : PiTensorProduct K (mkSpaces V0 V1₂ V2₂)) :
    (φ (MME.TensorQ.toQ (mkObj K V0 V1₁ V2₁ t₁))) ^ (((MME.mmTensorData K).θ₃ φ)⁻¹) +
    (φ (MME.TensorQ.toQ (mkObj K V0 V1₂ V2₂ t₂))) ^ (((MME.mmTensorData K).θ₃ φ)⁻¹) ≤
    (φ (MME.TensorQ.toQ (shared0Add t₁ t₂))) ^ (((MME.mmTensorData K).θ₃ φ)⁻¹) := by
  set d := (MME.mmTensorData K).θ₃ φ
  set x₁ := φ (MME.TensorQ.toQ (mkObj K V0 V1₁ V2₁ t₁))
  set x₂ := φ (MME.TensorQ.toQ (mkObj K V0 V1₂ V2₂ t₂))
  set y := φ (MME.TensorQ.toQ (shared0Add t₁ t₂))
  have hx₁_nn : 0 ≤ x₁ := by
    rw [← map_zero φ]; exact φ.monotone' ((MME.tensorPreorder K).zero_le _)
  have hx₂_nn : 0 ≤ x₂ := by
    rw [← map_zero φ]; exact φ.monotone' ((MME.tensorPreorder K).zero_le _)
  have hy_nn : 0 ≤ y := by
    rw [← map_zero φ]; exact φ.monotone' ((MME.tensorPreorder K).zero_le _)
  have hd_inv_pos : 0 < d⁻¹ := inv_pos.mpr hθ₃
  -- Both `T₁` and `T₂` restrict to `shared0Add t₁ t₂` by projecting onto `fst`/`snd` on modes `1, 2`.
  have hx₁_le_y : x₁ ≤ y := by
    let p1 : ∀ s : Fin 3, mkSpaces V0 (V1₁ × V1₂) (V2₁ × V2₂) s →ₗ[K] mkSpaces V0 V1₁ V2₁ s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.fst K V1₁ V1₂
        | ⟨2, _⟩ => LinearMap.fst K V2₁ V2₂
    let inc1 : ∀ s : Fin 3, mkSpaces V0 V1₁ V2₁ s →ₗ[K] mkSpaces V0 (V1₁ × V1₂) (V2₁ × V2₂) s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.inl K V1₁ V1₂
        | ⟨2, _⟩ => LinearMap.inl K V2₁ V2₂
    let inc2 : ∀ s : Fin 3, mkSpaces V0 V1₂ V2₂ s →ₗ[K] mkSpaces V0 (V1₁ × V1₂) (V2₁ × V2₂) s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.inr K V1₁ V1₂
        | ⟨2, _⟩ => LinearMap.inr K V2₁ V2₂
    refine φ.monotone' ⟨p1, ?_⟩
    show PiTensorProduct.map p1 (PiTensorProduct.map inc1 t₁ + PiTensorProduct.map inc2 t₂) = t₁
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    have h1 : (fun s => p1 s ∘ₗ inc1 s) = fun _ => LinearMap.id := by
      funext s; match s with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => ext x; rfl
      | ⟨2, _⟩ => ext x; rfl
    have h2 : PiTensorProduct.map (fun s => p1 s ∘ₗ inc2 s) = 0 := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
      exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) rfl
    rw [h1, h2, PiTensorProduct.map_id, LinearMap.id_apply, LinearMap.zero_apply, add_zero]
  have hx₂_le_y : x₂ ≤ y := by
    let p2 : ∀ s : Fin 3, mkSpaces V0 (V1₁ × V1₂) (V2₁ × V2₂) s →ₗ[K] mkSpaces V0 V1₂ V2₂ s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.snd K V1₁ V1₂
        | ⟨2, _⟩ => LinearMap.snd K V2₁ V2₂
    let inc1 : ∀ s : Fin 3, mkSpaces V0 V1₁ V2₁ s →ₗ[K] mkSpaces V0 (V1₁ × V1₂) (V2₁ × V2₂) s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.inl K V1₁ V1₂
        | ⟨2, _⟩ => LinearMap.inl K V2₁ V2₂
    let inc2 : ∀ s : Fin 3, mkSpaces V0 V1₂ V2₂ s →ₗ[K] mkSpaces V0 (V1₁ × V1₂) (V2₁ × V2₂) s :=
      fun s => match s with
        | ⟨0, _⟩ => LinearMap.id
        | ⟨1, _⟩ => LinearMap.inr K V1₁ V1₂
        | ⟨2, _⟩ => LinearMap.inr K V2₁ V2₂
    refine φ.monotone' ⟨p2, ?_⟩
    show PiTensorProduct.map p2 (PiTensorProduct.map inc1 t₁ + PiTensorProduct.map inc2 t₂) = t₂
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    have h1 : PiTensorProduct.map (fun s => p2 s ∘ₗ inc1 s) = 0 := by
      apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
      exact MultilinearMap.map_coord_zero (tprod K) (1 : Fin 3) rfl
    have h2 : (fun s => p2 s ∘ₗ inc2 s) = fun _ => LinearMap.id := by
      funext s; match s with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => ext x; rfl
      | ⟨2, _⟩ => ext x; rfl
    rw [h1, h2, PiTensorProduct.map_id, LinearMap.id_apply, LinearMap.zero_apply, zero_add]
  -- Handle `x₁ = 0` or `x₂ = 0` trivially.
  by_cases h10 : x₁ = 0
  · rw [h10, Real.zero_rpow (ne_of_gt hd_inv_pos), zero_add]
    exact Real.rpow_le_rpow hx₂_nn hx₂_le_y (le_of_lt hd_inv_pos)
  by_cases h20 : x₂ = 0
  · rw [h20, Real.zero_rpow (ne_of_gt hd_inv_pos), add_zero]
    exact Real.rpow_le_rpow hx₁_nn hx₁_le_y (le_of_lt hd_inv_pos)
  have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁_nn (Ne.symm h10)
  have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂_nn (Ne.symm h20)
  set A := x₁ ^ d⁻¹
  set B := x₂ ^ d⁻¹
  set Y := y ^ d⁻¹
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hx₁_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hx₂_pos _
  have hY_nn : 0 ≤ Y := Real.rpow_nonneg hy_nn _
  set p := A / (A + B)
  set q := B / (A + B)
  have hp_pos : 0 < p := div_pos hA_pos (by linarith)
  have hq_pos : 0 < q := div_pos hB_pos (by linarith)
  have hpq : p + q = 1 := by
    simp only [p, q]; field_simp [ne_of_gt (by linarith : 0 < A + B)]
  refine le_of_pow_le_const_mul_succ_mul_pow (C := (2 : ℝ) ^ d⁻¹) hY_nn
    (Real.rpow_pos_of_pos (by norm_num) _) fun n hn => ?_
  -- Pick `r ∈ Finset.range (n + 1)` maximizing `(n.choose r) * p^r * q^(n - r)`.
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun r => (n.choose r : ℝ) * p ^ r * q ^ (n - r)) hne
  have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
  have hsum_binom : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * q ^ (n - j) = 1 := by
    have h := add_pow p q n
    rw [hpq, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmax_ge : 1 ≤ ((n + 1 : ℕ) : ℝ) * ((n.choose r : ℝ) * p ^ r * q ^ (n - r)) := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * q ^ (n - j) :=
          hsum_binom.symm
      _ ≤ ∑ _j ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * q ^ (n - r) :=
          Finset.sum_le_sum fun j hj => hr_max j hj
      _ = ((n + 1 : ℕ) : ℝ) * ((n.choose r : ℝ) * p ^ r * q ^ (n - r)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  -- Apply `weight_slice_bound` at `(r, n - r)`!
  set M := n.choose r
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast Nat.choose_pos hr_le
  have hsl := weight_slice_bound φ t₁ t₂ (n := n) (r := r) (m := n - r) (Nat.add_sub_of_le hr_le)
  dsimp only at hsl
  have hcancel : (M : ℝ) ^ d * x₁ ^ r * x₂ ^ (n - r) ≤ 2 * y ^ n := by
    have hcast : ((2 * M : ℕ) : ℝ) = (M : ℝ) * 2 := by push_cast; ring
    change (M : ℝ) * (M : ℝ) ^ d * x₁ ^ r * x₂ ^ (n - r) ≤ ((2 * M : ℕ) : ℝ) * y ^ n at hsl
    rw [hcast] at hsl
    have hmul : (M : ℝ) * ((M : ℝ) ^ d * x₁ ^ r * x₂ ^ (n - r)) ≤ (M : ℝ) * (2 * y ^ n) := by
      linarith
    exact le_of_mul_le_mul_left hmul hM_pos
  -- Raise both sides to `d⁻¹ > 0`!
  have hrpow := Real.rpow_le_rpow (by positivity) hcancel (le_of_lt hd_inv_pos)
  have hLHS_pow : ((M : ℝ) ^ d * x₁ ^ r * x₂ ^ (n - r)) ^ d⁻¹ =
      (M : ℝ) * A ^ r * B ^ (n - r) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (le_of_lt hM_pos), mul_inv_cancel₀ (ne_of_gt hθ₃), Real.rpow_one]
    rw [← Real.rpow_natCast x₁ r, ← Real.rpow_mul hx₁_nn, mul_comm (r : ℝ) d⁻¹,
      Real.rpow_mul hx₁_nn, Real.rpow_natCast]
    rw [← Real.rpow_natCast x₂ (n - r), ← Real.rpow_mul hx₂_nn, mul_comm ((n - r : ℕ) : ℝ) d⁻¹,
      Real.rpow_mul hx₂_nn, Real.rpow_natCast]
  have hRHS_pow : (2 * y ^ n) ^ d⁻¹ = (2 : ℝ) ^ d⁻¹ * Y ^ n := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast y n, ← Real.rpow_mul hy_nn, mul_comm (n : ℝ) d⁻¹,
      Real.rpow_mul hy_nn, Real.rpow_natCast]
  rw [hLHS_pow, hRHS_pow] at hrpow
  have hAB_eq : (M : ℝ) * A ^ r * B ^ (n - r) =
      ((M : ℝ) * p ^ r * q ^ (n - r)) * (A + B) ^ n := by
    have hA_eq : A ^ r = p ^ r * (A + B) ^ r := by
      have hA1 : A = p * (A + B) := by simp only [p]; field_simp [ne_of_gt (by linarith : 0 < A + B)]
      conv_lhs => rw [hA1]
      exact mul_pow _ _ _
    have hB_eq : B ^ (n - r) = q ^ (n - r) * (A + B) ^ (n - r) := by
      have hB1 : B = q * (A + B) := by simp only [q]; field_simp [ne_of_gt (by linarith : 0 < A + B)]
      conv_lhs => rw [hB1]
      exact mul_pow _ _ _
    have hpow_add : (A + B) ^ r * (A + B) ^ (n - r) = (A + B) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hr_le]
    calc (M : ℝ) * A ^ r * B ^ (n - r)
        = (M : ℝ) * (p ^ r * (A + B) ^ r) * (q ^ (n - r) * (A + B) ^ (n - r)) := by
            rw [hA_eq, hB_eq]
      _ = (M : ℝ) * p ^ r * q ^ (n - r) * ((A + B) ^ r * (A + B) ^ (n - r)) := by ring
      _ = ((M : ℝ) * p ^ r * q ^ (n - r)) * (A + B) ^ n := by rw [hpow_add]
  rw [hAB_eq] at hrpow
  calc (A + B) ^ n
      = 1 * (A + B) ^ n := (one_mul _).symm
    _ ≤ (((n + 1 : ℕ) : ℝ) * ((M : ℝ) * p ^ r * q ^ (n - r))) * (A + B) ^ n :=
        mul_le_mul_of_nonneg_right hmax_ge (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) * (((M : ℝ) * p ^ r * q ^ (n - r)) * (A + B) ^ n) := by ring
    _ ≤ ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d⁻¹ * Y ^ n) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (2 : ℝ) ^ d⁻¹ * ((n + 1 : ℕ) : ℝ) * Y ^ n := by ring
