-- Prove2me | solution 1 for PhotonicLXEB.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T22:41:26.868491+00:00
-- url     : https://prove2.me/submissions/501b9b66-276c-40e8-856e-cb8670cf3d74

import Mathlib
import Definitions.hex_ed.hex_58.Def_PhotonicLXEB_youngProj
import Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Definitions.hex_04.hex_24.Def_PhotonicLXEB_swapCoeff
/- Kolarovszki, Kaposi, Zimborás and Oszmaniec, arXiv:2604.15258v2, Lemma 1,
   Eqs. (22)–(25) and Appendix A. The proof uses the ordered sum of swaps
   to separate the images of the Young symmetrizers, then identifies the
   normalization by finite cancellation. Formal statement and PhotonicLXEB
   definitions by Iris Ye. Proof by Shannon (OpenAI Codex, GPT-6) and Codex
   subagents under the direction of Alexander Richard Towell. -/

open Matrix
namespace PhotonicLXEB.Young
open Equiv
variable {m N k : ℕ}

def A (m N k : ℕ) : Op m N :=
  ∑ τ ∈ rowGroup N k, permOp τ

noncomputable def B (m N k : ℕ) : Op m N :=
  ∑ π ∈ colGroup N k, ((Perm.sign π : ℤ) : ℂ) • permOp π

def T (m N : ℕ) : Op m N :=
  ∑ i : Fin N, ∑ j : Fin N, permOp (swap i j)

def ev (N k : ℕ) : ℂ :=
  ((N-k:ℕ) : ℂ)^2 + (k:ℂ)^2 - 2*k

lemma rep (π σ : Perm (Fin N)) : permOp (m:=m) (π*σ) = permOp π * permOp σ := by
  ext i j
  have hl (X : Op m N) : (permOp (m:=m) π * X) i j = X (i ∘ π) j := by
    simp [Matrix.mul_apply, permOp, ite_mul]
  rw [hl]
  rfl

lemma rep_one : permOp (m:=m) (1 : Perm (Fin N)) = 1 := by
  ext i j
  simp [permOp,Matrix.one_apply,eq_comm]

lemma rep_adj (π : Perm (Fin N)) : (permOp (m:=m) π)ᴴ = permOp π⁻¹ := by
  ext i j
  have eq : i = j ∘ π ↔ j = i ∘ ⇑π⁻¹ := by
    constructor
    · rintro rfl
      ext x
      simp
    · rintro rfl
      ext x
      simp
  simp [permOp,Matrix.conjTranspose_apply,eq]

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Equiv
variable {m N k : ℕ}

lemma swap_conjugacy (τ : Perm (Fin N)) (i j : Fin N) :
    τ * swap i j = swap (τ i) (τ j) * τ := by
  apply Equiv.ext
  intro x
  simp only [Perm.mul_apply, swap_apply_def, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> rfl

lemma Tcentral (τ : Perm (Fin N)) :
    T m N * permOp τ = permOp τ * T m N := by
  rw [T, Finset.sum_mul, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv τ
  intro i
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Fintype.sum_equiv τ
  intro j
  rw [← rep, ← rep, swap_conjugacy]

lemma row_swap {i j : Fin N} (h : i.val < N-k ↔ j.val < N-k) :
    A m N k * permOp (swap i j) = A m N k := by
  have hs : ∀ τ ∈ rowGroup N k, τ * swap i j ∈ rowGroup N k := by
    intro τ ht
    rw [rowGroup, Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, fun x => ?_⟩
    rw [Perm.mul_apply, ht.2, swap_apply_def]
    split_ifs with hi hj
    · subst x; exact h.symm
    · subst x; exact h
    · rfl
  rw [A, Finset.sum_mul]
  refine Finset.sum_nbij' (· * swap i j) (· * swap i j) hs hs ?_ ?_ ?_
  · intro x _
    rw [mul_assoc, Equiv.swap_mul_self,mul_one]
  · intro x _
    rw [mul_assoc, Equiv.swap_mul_self,mul_one]
  · intro x _
    exact (rep x _).symm

lemma col_swap {i j : Fin N} (h : colIdx N k i = colIdx N k j) (hne : i ≠ j) :
    permOp (m:=m) (swap i j) * B m N k = -B m N k := by
  have hs : ∀ τ ∈ colGroup N k, swap i j * τ ∈ colGroup N k := by
    intro τ ht
    rw [colGroup, Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, fun x => ?_⟩
    rw [Perm.mul_apply]
    refine Eq.trans ?_ (ht.2 x)
    rw [swap_apply_def]
    split_ifs with hi hj
    · rw [hi, h]
    · rw [hj, h]
    · rfl
  rw [B, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (swap i j * ·) (swap i j * ·) hs hs ?_ ?_ ?_
  · intro x _
    rw [← mul_assoc, Equiv.swap_mul_self,one_mul]
  · intro x _
    rw [← mul_assoc, Equiv.swap_mul_self,one_mul]
  · intro x _
    rw [Perm.sign_mul, Perm.sign_swap hne, rep, mul_smul_comm]
    simp

lemma off_vertical (i a j : Fin N) (hai : i ≠ a) (haj : a ≠ j)
    (hs : i.val < N-k ↔ a.val < N-k) (hc : colIdx N k a = colIdx N k j) :
    A m N k * permOp (swap i j) * B m N k = 0 := by
  have hw := swap_conjugacy (swap i j) a j
  rw [swap_apply_of_ne_of_ne hai.symm haj, swap_apply_right, swap_comm a i] at hw
  have e : A m N k * permOp (swap i j) * B m N k =
      -(A m N k * permOp (swap i j) * B m N k) := by
    calc
      _ = A m N k * permOp (swap i a) * permOp (swap i j) * B m N k := by
        rw [row_swap hs]
      _ = _ := by
        rw [mul_assoc (A m N k), ← rep, ← hw, rep, ← mul_assoc, mul_assoc _ _ (B m N k),
          col_swap hc haj,mul_neg]
  ext x y
  have he := congrArg (fun M : Op m N => M x y) e
  simp only [Matrix.neg_apply] at he
  rw [Matrix.zero_apply]
  linear_combination he / 2

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Equiv
variable {m N k : ℕ}

def top (N k : ℕ) := Finset.univ.filter (fun i : Fin N => i.val < N-k)
def bot (N k : ℕ) := Finset.univ.filter (fun i : Fin N => ¬ i.val < N-k)

lemma card_top (N k : ℕ) : (top N k).card = N-k := by
  have e : top N k =
      Finset.univ.image (fun i : Fin (N-k) => Fin.castLE (Nat.sub_le N k) i) := by
    ext i
    simp only [top,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [e, Finset.card_image_of_injective _ (by
    intro i j h
    exact Fin.ext (congrArg (fun i : Fin N => i.val) h)), Finset.card_fin]

lemma card_bot (hk : k ≤ N) : (bot N k).card = k := by
  have he : (top N k).card + (bot N k).card = N := by
    rw [top,bot,Finset.card_filter_add_card_filter_not,Finset.card_fin]
  rw [card_top] at he
  omega

noncomputable def middle (m N k : ℕ) (i j : Fin N) : Op m N :=
  A m N k * permOp (swap i j) * B m N k

lemma across (hk : 2*k ≤ N) (j : Fin N) (hj : j ∈ bot N k) :
    (∑ i ∈ top N k, middle m N k i j) = -youngSym m N k := by
  have hj' := (Finset.mem_filter.mp hj).2
  let a : Fin N := ⟨j.val-(N-k),by omega⟩
  have ha : a.val < N-k := by dsimp [a]; omega
  have hne : a ≠ j := by intro h; rw [h] at ha; contradiction
  have hc : colIdx N k a = colIdx N k j := by
    rw [colIdx,colIdx,if_pos ha,if_neg hj']
  rw [Finset.sum_eq_single_of_mem (s:=top N k) a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)]
  · rw [middle,mul_assoc,col_swap hc hne,mul_neg]
    rfl
  · intro b hb hba
    exact off_vertical b a j hba hne (iff_of_true (Finset.mem_filter.mp hb).2 ha) hc

lemma same (s : Finset (Fin N))
    (h : ∀ i ∈ s, ∀ j ∈ s, i.val < N-k ↔ j.val < N-k) :
    (∑ i ∈ s, ∑ j ∈ s, middle m N k i j) = s.card • s.card • youngSym m N k := by
  rw [← Finset.sum_const, ← Finset.sum_const]
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [middle, row_swap (h i hi j hj)]
  rfl

lemma central_eigen (hk : 2*k ≤ N) :
    T m N * youngSym m N k = ev N k • youngSym m N k := by
  have commute : T m N * A m N k = A m N k * T m N := by
    simp only [A, Finset.mul_sum, Finset.sum_mul, Tcentral]
  have he : T m N * youngSym m N k =
      ∑ i, ∑ j, middle m N k i j := by
    change T m N * (A m N k * B m N k) = _
    rw [← mul_assoc, commute]
    simp only [T,middle,Finset.mul_sum,Finset.sum_mul]
  have add (f : Fin N → Op m N) :
      (∑ i, f i) = (∑ i ∈ top N k, f i) + ∑ i ∈ bot N k, f i :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < N-k) f).symm
  have h₁ : (∑ i ∈ top N k, ∑ j ∈ top N k, middle m N k i j) =
      (N-k) • (N-k) • youngSym m N k := by
    rw [same (k:=k) (top N k) (fun i hi j hj =>
      iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2), card_top]
  have h₂ : (∑ i ∈ bot N k, ∑ j ∈ bot N k, middle m N k i j) =
      k • k • youngSym m N k := by
    rw [same (k:=k) (bot N k) (fun i hi j hj =>
      iff_of_false (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2), card_bot (by omega)]
  have h₃ : (∑ j ∈ bot N k, ∑ i ∈ top N k, middle m N k i j) =
      k • (-youngSym m N k) := by
    rw [Finset.sum_congr rfl (fun j hj => across (m:=m) hk j hj),Finset.sum_const,card_bot (by omega)]
  have h₄ : (∑ i ∈ top N k, ∑ j ∈ bot N k, middle m N k i j) =
      k • (-youngSym m N k) := Finset.sum_comm.trans h₃
  have h₅ : (∑ i ∈ bot N k, ∑ j ∈ top N k, middle m N k i j) =
      k • (-youngSym m N k) := by
    refine Eq.trans ?_ h₃
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [middle, Equiv.swap_comm,middle]
  rw [he,add]
  simp_rw [add (middle m N k _), Finset.sum_add_distrib]
  rw [h₁,h₂,h₄,h₅]
  ext x y
  simp only [ev, Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply]
  simp only [nsmul_eq_mul,smul_eq_mul]
  ring

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Equiv
variable {m N k : ℕ}

lemma lin_prod (A B : Op m N) (x : EuclideanSpace ℂ (Tup m N)) :
    Matrix.toEuclideanLin (A*B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  change WithLp.toLp 2 ((A*B) *ᵥ x.ofLp) = WithLp.toLp 2 (A *ᵥ (B *ᵥ x.ofLp))
  rw [Matrix.mulVec_mulVec]

lemma iso_eigen (hk : 2*k ≤ N) (x : EuclideanSpace ℂ (Tup m N)) (hx : x ∈ isotypic m N k) :
    Matrix.toEuclideanLin (T m N) x = ev N k • x := by
  have hs : isotypic m N k ≤ Module.End.eigenspace (Matrix.toEuclideanLin (T m N)) (ev N k) := by
    rw [isotypic]
    refine iSup_le ?_
    intro π
    rintro _ ⟨y,rfl⟩
    rw [Module.End.mem_eigenspace_iff, ← lin_prod, ← mul_assoc, ← mul_assoc, Tcentral,
      mul_assoc (permOp π),central_eigen hk, mul_smul_comm,smul_mul_assoc, map_smul,
      LinearMap.smul_apply]
  exact Module.End.mem_eigenspace_iff.mp (hs hx)

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

open Matrix Equiv
open scoped ComplexInnerProductSpace

variable {m n : ℕ}

/- The tensor-coordinate identities here reuse our SwapCount lemmas from
   PhotonicLXEB.proposition_9 (819c09c7-7db9-4dfa-926e-549cc4dd9ba8). -/
namespace TensorCoord
def glue (i j : Tup m n) : Tup m (2*n) :=
  fun k => if h : k.val < n then i ⟨k,h⟩ else j ⟨k.val-n, by omega⟩

@[simp] lemma fst_glue (i j : Tup m n) : fstHalf (glue i j) = i := by
  funext a
  simp [fstHalf, glue]

@[simp] lemma snd_glue (i j : Tup m n) : sndHalf (glue i j) = j := by
  funext a
  simp [sndHalf, glue]

lemma glue_halves (k : Tup m (2*n)) : glue (fstHalf k) (sndHalf k) = k := by
  ext a
  simp only [glue, fstHalf, sndHalf]
  split
  · rfl
  · congr 2
    apply Fin.ext
    simp only
    omega

def splitCopies (m n : ℕ) : Tup m (2*n) ≃ (Tup m n × Tup m n) where
  toFun k := (fstHalf k, sndHalf k)
  invFun k := glue k.1 k.2
  left_inv := glue_halves
  right_inv k := by simp

lemma mul_otimes (A B C D : Op m n) :
    otimes A B * otimes C D = otimes (A*C) (B*D) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, otimes, Matrix.of_apply]
  let f (x : Tup m n × Tup m n) : ℂ :=
    (A (fstHalf i) x.1 * C x.1 (fstHalf j)) *
    (B (sndHalf i) x.2 * D x.2 (sndHalf j))
  calc
    _ = ∑ x, f x := by
      refine Fintype.sum_equiv (splitCopies m n) _ _ ?_
      intro k
      simp only [f, splitCopies, Equiv.coe_fn_mk]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [f, Finset.mul_sum]


end TensorCoord

lemma sym_idem (m n : ℕ) : symProj m n * symProj m n = symProj m n := by
  have hl (π : Perm (Fin n)) : permOp π * symProj m n = symProj m n := by
    unfold symProj
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun i => (rep π i).symm
  nth_rw 1 [symProj]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [hl]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
  exact_mod_cast Nat.factorial_ne_zero n

lemma sym_herm (m n : ℕ) : (symProj m n)ᴴ = symProj m n := by
  rw [symProj, conjTranspose_smul, conjTranspose_sum]
  simp only [star_inv₀, star_natCast, rep_adj]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv (Perm (Fin n))) _ _ fun _ => rfl

lemma tensor_idem (m n : ℕ) :
    otimes (symProj m n) (symProj m n) * otimes (symProj m n) (symProj m n) =
      otimes (symProj m n) (symProj m n) := by
  rw [TensorCoord.mul_otimes, sym_idem]

lemma tensor_herm (m n : ℕ) :
    (otimes (symProj m n) (symProj m n))ᴴ = otimes (symProj m n) (symProj m n) := by
  have h (i j : Tup m n) : star (symProj m n j i) = symProj m n i j := by
    change ((symProj m n)ᴴ) i j = _
    rw [sym_herm]
  ext i j
  simp only [Matrix.conjTranspose_apply, otimes, Matrix.of_apply, star_mul, h, mul_comm]

lemma swap_sum_herm (m N : ℕ) : (T m N)ᴴ = T m N := by
  simp only [T, conjTranspose_sum, rep_adj, Equiv.swap_inv]

lemma ev_ne {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) :
    ev (2*n) i ≠ ev (2*n) j := by
  intro e
  have h : ((2*n : ℂ) - i)^2 + (i:ℂ)^2 - 2*i =
      ((2*n : ℂ) - j)^2 + (j:ℂ)^2 - 2*j := by
    simpa only [ev, Nat.cast_sub (show i ≤ 2*n by omega), Nat.cast_sub (show j ≤ 2*n by omega),
      Nat.cast_mul, Nat.cast_ofNat] using e
  have hn : (i:ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have hpos : i + j ≠ 2*n + 1 := by omega
  have ht : (i:ℂ) + j - (2*n+1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpos)
  apply mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) (mul_ne_zero hn ht)
  linear_combination h

lemma herm_inner {N : ℕ} {M : Op m N} (h : Mᴴ = M)
    (x y : EuclideanSpace ℂ (Tup m N)) :
    inner ℂ (M.toEuclideanLin x) y = inner ℂ x (M.toEuclideanLin y) := by
  have he : M.IsHermitian := h
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr he) x y


lemma orthogonal_iso
    (heig : ∀ k ≤ n, ∀ x ∈ isotypic m (2*n) k,
      Matrix.toEuclideanLin (T m (2*n)) x = ev (2*n) k • x)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j)
    {x y : EuclideanSpace ℂ (Tup m (2*n))}
    (hx : x ∈ isotypic m (2*n) i) (hy : y ∈ isotypic m (2*n) j) :
    inner ℂ x y = 0 := by
  have h := herm_inner (swap_sum_herm m (2*n)) x y
  rw [heig i hi x hx, heig j hj y hy, inner_smul_left, inner_smul_right] at h
  have hreal : star (ev (2*n) i) = ev (2*n) i := by simp [ev]
  rw [show starRingEnd ℂ (ev (2*n) i) = ev (2*n) i from hreal] at h
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr h))).resolve_left
    (sub_ne_zero.mpr (ev_ne hi hj hne))

lemma tensor_fixes {y : EuclideanSpace ℂ (Tup m (2*n))} (hy : y ∈ symSym m n) :
    Matrix.toEuclideanLin (otimes (symProj m n) (symProj m n)) y = y := by
  obtain ⟨z, rfl⟩ := hy
  let E := otimes (symProj m n) (symProj m n)
  change WithLp.toLp 2 (E *ᵥ (E *ᵥ z.ofLp)) = WithLp.toLp 2 (E *ᵥ z.ofLp)
  rw [Matrix.mulVec_mulVec]
  unfold E
  rw [tensor_idem]

theorem characterize (X : ℕ → Op m (2*n))
    (hmem : ∀ k ≤ n, LinearMap.range (Matrix.toEuclideanLin (X k)) ≤
      symSym m n ⊓ isotypic m (2*n) k)
    (hsum : (∑ k ∈ Finset.range (n+1), X k) = otimes (symProj m n) (symProj m n))
    (heig : ∀ k ≤ n, ∀ x ∈ isotypic m (2*n) k,
      Matrix.toEuclideanLin (T m (2*n)) x = ev (2*n) k • x)
    (k : ℕ) (hk : k ≤ n) : X k = youngProj m n k := by
  let U := symSym m n ⊓ isotypic m (2*n) k
  apply Matrix.toEuclideanLin.injective
  rw [youngProj, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change (X k).toEuclideanLin x = U.starProjection x
  have hm : (X k).toEuclideanLin x ∈ U := hmem k hk ⟨x, rfl⟩
  have hor : x - (X k).toEuclideanLin x ∈ Uᗮ := by
    intro y hy
    rw [inner_sub_right, sub_eq_zero]
    calc
      inner ℂ y x = inner ℂ y ((otimes (symProj m n) (symProj m n)).toEuclideanLin x) := by
        rw [← herm_inner (tensor_herm m n), tensor_fixes hy.1]
      _ = ∑ i ∈ Finset.range (n+1), inner ℂ y ((X i).toEuclideanLin x) := by
        rw [← hsum, map_sum, LinearMap.sum_apply, inner_sum]
      _ = _ := by
        refine Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)) ?_
        intro j hj hjk
        have jn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact orthogonal_iso heig hk jn hjk.symm hy.2 (hmem j jn ⟨x, rfl⟩).2
  have hz := (U.starProjection_apply_eq_zero_iff).mpr hor
  rw [map_sub, U.starProjection_eq_self_iff.mpr hm, sub_eq_zero] at hz
  exact hz.symm

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

open Matrix Equiv

noncomputable abbrev E (m n : ℕ) := otimes (symProj m n) (symProj m n)

def first (n : ℕ) : Finset (Fin (2*n)) :=
  Finset.univ.filter (fun i => i.val < n)

def level (n : ℕ) (π : Perm (Fin (2*n))) : ℕ :=
  ((first n).filter (fun i => n ≤ (π i).val)).card

variable {n : ℕ}

/-- Match each source and image half simultaneously. The fiber equivalence
adapts Resolve.fuseFiber from our proof of PhotonicLXEB.lemma_3. -/
private theorem matchColors {α β : Type} [Fintype α] [DecidableEq β]
    (i j : α → β)
    (h : ∀ b, Fintype.card {x // i x = b} = Fintype.card {x // j x = b}) :
    ∃ e : Perm α, ∀ x, i x = j (e x) := by
  let p (b : β) := Fintype.equivOfCardEq (h b)
  refine ⟨((Equiv.sigmaFiberEquiv i).symm.trans (Equiv.sigmaCongrRight p)).trans
    (Equiv.sigmaFiberEquiv j), fun x => ?_⟩
  exact (p (i x) ⟨x,rfl⟩).2.symm

private def side (i : Fin (2*n)) : Bool := decide (i.val < n)

private def countCell (π : Perm (Fin (2*n))) (b c : Bool) :=
  ((Finset.univ.filter (fun i => side (n:=n) i = b)).filter
    (fun i => side (π i) = c)).card

private lemma cell_rows (π : Perm (Fin (2*n))) (b : Bool) :
    countCell π b true + countCell π b false =
      (Finset.univ.filter (fun i => side (n:=n) i = b)).card := by
  simpa [countCell] using @Finset.card_filter_add_card_filter_not _
    (Finset.univ.filter (fun i => side (n:=n) i = b)) (fun i => side (π i) = true) inferInstance

private lemma cell_cols (π : Perm (Fin (2*n))) (c : Bool) :
    countCell π true c + countCell π false c =
      (Finset.univ.filter (fun i => side (n:=n) i = c)).card := by
  have hm : (Finset.univ.filter (fun i => side (π i) = c)).card =
      (Finset.univ.filter (fun i => side (n:=n) i = c)).card := by
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · exact fun _ _ _ _ h => π.injective h
    · intro i hi
      exact ⟨π.symm i, by simpa using hi, π.apply_symm_apply _⟩
  rw [← hm]
  simpa [countCell, Finset.filter_filter, and_comm] using @Finset.card_filter_add_card_filter_not _
    (Finset.univ.filter (fun i => side (π i) = c)) (fun i => side (n:=n) i = true) inferInstance

private lemma count_eq_level (π : Perm (Fin (2*n))) : countCell π true false = level n π := by
  simp [level, first, countCell, side]

private lemma cells_eq (π σ : Perm (Fin (2*n))) (h : level n π = level n σ) :
    ∀ b c, countCell π b c = countCell σ b c := by
  rw [← count_eq_level π, ← count_eq_level σ] at h
  have h₁ := (cell_rows π true).trans (cell_rows σ true).symm
  have h₂ := (cell_cols π true).trans (cell_cols σ true).symm
  have h₃ := (cell_rows π false).trans (cell_rows σ false).symm
  intro b c
  cases b <;> cases c <;> omega

private lemma matching_halves (π σ : Perm (Fin (2*n))) (h : level n π = level n σ) :
    ∃ τ : Perm (Fin (2*n)), (∀ i, (τ i).val < n ↔ i.val < n) ∧
      ∀ i, (σ (τ i)).val < n ↔ (π i).val < n := by
  let col (p : Perm (Fin (2*n))) (i : Fin (2*n)) := (side (n:=n) i, side (p i))
  have hc (p : Perm (Fin (2*n))) (b c : Bool) :
      Fintype.card {x // col p x = (b,c)} = countCell p b c := by
    simp [Fintype.card_subtype, countCell, Finset.filter_filter, col]
  have eq (t : Bool × Bool) : Fintype.card {x // col π x = t} =
      Fintype.card {x // col σ x = t} := by
    obtain ⟨b,c⟩ := t
    rw [hc, hc, cells_eq π σ h]
  obtain ⟨τ, ht⟩ := matchColors (col π) (col σ) eq
  refine ⟨τ, ?_, ?_⟩
  · intro i
    simpa [col, side] using (congrArg Prod.fst (ht i)).symm
  · intro i
    simpa [col, side] using (congrArg Prod.snd (ht i)).symm

private lemma split_halves (π : Perm (Fin (2*n))) (hp : ∀ i, (π i).val < n ↔ i.val < n) :
    ∃ p q : Perm (Fin n), ∀ m (x : Tup m (2*n)),
      fstHalf (x ∘ π) = fstHalf x ∘ p ∧ sndHalf (x ∘ π) = sndHalf x ∘ q := by
  let l (i : Fin n) : Fin (2*n) := ⟨i.val, by omega⟩
  let r (i : Fin n) : Fin (2*n) := ⟨n+i.val, by omega⟩
  have hl (i : Fin n) : (π (l i)).val < n := (hp _).mpr i.isLt
  have hr (i : Fin n) : n ≤ (π (r i)).val := by
    have ha := hp (r i)
    change (π (r i)).val < n ↔ n + i.val < n at ha
    omega
  let a (i : Fin n) : Fin n := ⟨(π (l i)).val, hl i⟩
  let b (i : Fin n) : Fin n := ⟨(π (r i)).val - n, by omega⟩
  have hai : Function.Injective a := by
    intro i j h
    have h₁ : π (l i) = π (l j) := by
      apply Fin.ext
      exact (congrArg Fin.val h : (a i).val = (a j).val)
    apply Fin.ext
    exact (congrArg Fin.val (π.injective h₁) : (l i).val = (l j).val)
  have hbi : Function.Injective b := by
    intro i j h
    have h₁ : (π (r i)).val - n = (π (r j)).val - n := congrArg Fin.val h
    have h₂ : π (r i) = π (r j) := Fin.ext (by have := hr i; have := hr j; omega)
    have h₃ : n + i.val = n + j.val := congrArg Fin.val (π.injective h₂)
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.mp hai),
    Equiv.ofBijective b (Finite.injective_iff_bijective.mp hbi), ?_⟩
  intro m x
  constructor
  · funext i
    rfl
  · funext i
    change x (π (r i)) = x (r (b i))
    exact congrArg x (Fin.ext (by change (π (r i)).val = n + ((π (r i)).val - n)
                                  exact (Nat.add_sub_of_le (hr i)).symm))

private lemma sym_invariant (m : ℕ) (π : Perm (Fin n)) :
    permOp π * symProj m n = symProj m n := by
  unfold symProj
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun i => (rep π i).symm

private lemma perm_entry {m N : ℕ} (π : Perm (Fin N)) (X : Op m N)
    (i j : Tup m N) : (permOp (m:=m) π * X) i j = X (i ∘ π) j := by
  simp [Matrix.mul_apply, permOp, ite_mul]

lemma half_left (m : ℕ) (π : Perm (Fin (2*n))) (hp : ∀ i, (π i).val < n ↔ i.val < n) :
    permOp π * E m n = E m n := by
  obtain ⟨p,q,h⟩ := split_halves π hp
  ext i j
  rw [perm_entry]
  simp only [E, otimes, Matrix.of_apply, (h m i).1, (h m i).2]
  rw [← perm_entry p (symProj m n) (fstHalf i) (fstHalf j),
    ← perm_entry q (symProj m n) (sndHalf i) (sndHalf j), sym_invariant, sym_invariant]

lemma half_right (m : ℕ) (π : Perm (Fin (2*n))) (hp : ∀ i, (π i).val < n ↔ i.val < n) :
    E m n * permOp π = E m n := by
  have hinv (i : Fin (2*n)) : (π⁻¹ i).val < n ↔ i.val < n := by
    simpa using (hp (π⁻¹ i)).symm
  have eq := congrArg Matrix.conjTranspose (half_left m _ hinv)
  rwa [conjTranspose_mul, rep_adj, inv_inv, E, tensor_herm] at eq

theorem double_equal (m n : ℕ) (π σ : Perm (Fin (2*n))) (h : level n π = level n σ) :
    E m n * permOp π * E m n = E m n * permOp σ * E m n := by
  obtain ⟨τ, ht, hστ⟩ := matching_halves π σ h
  let γ := σ * τ * π⁻¹
  have hg (i : Fin (2*n)) : (γ i).val < n ↔ i.val < n := by
    simpa [γ] using hστ (π⁻¹ i)
  have hgπ : γ * π = σ * τ := by simp [γ]
  calc
    _ = E m n * permOp (γ * π) * E m n := by
      rw [rep, ← mul_assoc, half_right m γ hg]
    _ = _ := by rw [hgπ, rep, mul_assoc, mul_assoc, half_left m τ ht, mul_assoc]

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

open Matrix Equiv

variable {n q : ℕ}

/-- The canonical product uses the same last-index splitting as SwapCount.partial_step
in our proof of PhotonicLXEB.proposition_9, 819c09c7-7db9-4dfa-926e-549cc4dd9ba8. -/
private def crossSwap (h : q < n) : Perm (Fin (2*n)) :=
  swap ⟨q,by omega⟩ ⟨q+n,by omega⟩

def canonical (h : q ≤ n) : Perm (Fin (2*n)) :=
  ((List.finRange q).map fun a => crossSwap (lt_of_lt_of_le a.isLt h)).prod

private lemma canon_step (h : q < n) :
    canonical (Nat.succ_le_iff.mpr h) = canonical h.le * crossSwap h := by
  simp only [canonical, List.finRange_succ_last, List.map_append, List.map_map,
    List.map_singleton, List.prod_append, List.prod_singleton]
  rfl

private lemma canon_far (h : q ≤ n) (i : Fin (2*n)) (hi : q+n ≤ i.val) :
    canonical h i = i := by
  induction q with
  | zero => simp [canonical]
  | succ q ih =>
    have ht : q < n := h
    have hn : crossSwap ht i = i := by
      apply Equiv.swap_apply_of_ne_of_ne <;> intro e
      · have hq : i.val = q := congrArg Fin.val e
        omega
      · have hq : i.val = q+n := congrArg Fin.val e
        omega
    rw [canon_step ht, Perm.mul_apply, hn, ih ht.le (by omega)]

lemma canon_flip (h : q ≤ n) (i : Fin (2*n)) (hi : i.val < n) :
    n ≤ (canonical h i).val ↔ i.val < q := by
  induction q with
  | zero => simp [canonical, hi.not_ge]
  | succ q ih =>
    have ht : q < n := h
    rw [canon_step ht, Perm.mul_apply]
    by_cases hq : i.val = q
    · have hi' : i = (⟨q,by omega⟩ : Fin (2*n)) := Fin.ext hq
      rw [hi', crossSwap, Equiv.swap_apply_left, canon_far ht.le _ (by exact le_rfl)]
      simp
    · have hn : crossSwap ht i = i := by
        apply Equiv.swap_apply_of_ne_of_ne <;> intro e
        · exact hq (congrArg Fin.val e)
        · have he : i.val = q+n := congrArg Fin.val e
          omega
      rw [hn, ih ht.le]
      omega

lemma card_first (n : ℕ) : (first n).card = n := by
  exact (show (first n).card = (Finset.range n).card from by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · simp [first]
    · exact fun _ _ _ _ h => Fin.ext h
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact ⟨⟨i,by omega⟩, by simpa [first] using hi', rfl⟩).trans (Finset.card_range n)

lemma level_le (π : Perm (Fin (2*n))) : level n π ≤ n := by
  exact (Finset.card_filter_le _ _).trans (card_first n).le

lemma level_canonical (h : q ≤ n) : level n (canonical h) = q := by
  unfold level
  refine Eq.trans ?_ (Finset.card_range q)
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    have ht := Finset.mem_filter.mp hi
    exact Finset.mem_range.mpr ((canon_flip h i (Finset.mem_filter.mp ht.1).2).mp ht.2)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hin : i < n := by omega
    refine ⟨⟨i,by omega⟩, Finset.mem_filter.mpr ⟨by simpa [first] using hin, ?_⟩, rfl⟩
    exact (canon_flip h _ hin).mpr hi'

lemma canonical_rep (m : ℕ) (h : q ≤ n) : permOp (m:=m) (canonical h) = swapProd m n q := by
  let ϕ : Perm (Fin (2*n)) →* Op m (2*n) :=
    ⟨⟨permOp,rep_one⟩,rep⟩
  have law (r : ℕ) (hr : r ≤ n) (e : r = q) :
      ((List.finRange r).map fun a => permOp (m:=m) (crossSwap (lt_of_lt_of_le a.isLt hr))).prod =
      ((List.finRange q).map fun a => permOp (m:=m) (crossSwap (lt_of_lt_of_le a.isLt h))).prod := by
    subst r
    rfl
  change ϕ (canonical h) = _
  rw [canonical, map_list_prod, List.map_map]
  exact (law (min q n) (min_le_right _ _) (min_eq_left h)).symm

theorem project_perm (m n : ℕ) (π : Perm (Fin (2*n))) :
    E m n * permOp π * E m n = bswap m n (level n π) := by
  rw [double_equal m n π (canonical (level_le π)) (level_canonical (level_le π)).symm,
    canonical_rep]
  rfl

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

open Matrix Equiv

variable {m n : ℕ}

private def before (i : Fin n) : Fin (2*n) := ⟨i.val, by omega⟩
private def after (i : Fin n) : Fin (2*n) := ⟨n+i.val, by omega⟩

private theorem two_halves {p : Fin (2*n) → Prop}
    (hl : ∀ i : Fin n, p (before i)) (hr : ∀ i : Fin n, p (after i)) :
    ∀ i, p i := by
  intro i
  by_cases h : i.val < n
  · exact hl ⟨i.val,h⟩
  · have he : after (n:=n) ⟨i.val - n, by omega⟩ = i := by
      apply Fin.ext
      exact Nat.add_sub_of_le (by omega)
    exact he ▸ hr _

private def halves (π σ : Perm (Fin n)) (i : Fin (2*n)) : Fin (2*n) :=
  if h : i.val < n then before (π ⟨i,h⟩) else after (σ ⟨i.val-n,by omega⟩)

private lemma halves_l (π σ : Perm (Fin n)) (i : Fin n) :
    halves π σ (before i) = before (π i) := by simp [halves, before]

private lemma halves_r (π σ : Perm (Fin n)) (i : Fin n) :
    halves π σ (after i) = after (σ i) := by simp [halves, after]

def paired (π σ : Perm (Fin n)) : Perm (Fin (2*n)) where
  toFun := halves π σ
  invFun := halves π⁻¹ σ⁻¹
  left_inv := by
    apply two_halves <;> intro i <;> simp [halves_l, halves_r]
  right_inv := by
    apply two_halves <;> intro i <;> simp [halves_l, halves_r]

lemma rep_paired (m : ℕ) (π σ : Perm (Fin n)) :
    permOp (m:=m) (paired π σ) = otimes (permOp π) (permOp σ) := by
  ext i j
  have hi : j = i ∘ paired π σ ↔
      fstHalf j = fstHalf i ∘ π ∧ sndHalf j = sndHalf i ∘ σ := by
    constructor
    · rintro rfl
      constructor
      · funext a
        exact congrArg i (halves_l π σ a)
      · funext a
        exact congrArg i (halves_r π σ a)
    · rintro ⟨p,q⟩
      funext a
      induction a using two_halves with
      | hl a => exact (congrFun p a).trans (congrArg i (halves_l π σ a)).symm
      | hr a => exact (congrFun q a).trans (congrArg i (halves_r π σ a)).symm
  simp only [otimes, permOp, Matrix.of_apply, hi]
  split_ifs <;> simp_all

lemma expand_tensor (m n : ℕ) :
    E m n = ((n.factorial : ℂ)⁻¹)^2 •
      ∑ π : Perm (Fin n), ∑ σ : Perm (Fin n), permOp (m:=m) (paired π σ) := by
  simp_rw [rep_paired]
  ext i j
  simp only [E, otimes, symProj, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem zero_swap (m n : ℕ) : bswap m n 0 = E m n := by
  have empty (q : ℕ) (hq : q = 0) (f : Fin q → Op m (2*n)) :
      ((List.finRange q).map f).prod = 1 := by
    subst q
    simp
  have hz : swapProd m n 0 = 1 := empty _ (Nat.zero_min n) _
  rw [bswap, hz, mul_one, tensor_idem]

private lemma lin_pairing {N : ℕ} (A B : Op m N) (x : EuclideanSpace ℂ (Tup m N)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  change WithLp.toLp 2 ((A * B) *ᵥ x.ofLp) = WithLp.toLp 2 (A *ᵥ (B *ᵥ x.ofLp))
  rw [Matrix.mulVec_mulVec]

private lemma perm_shape {N : ℕ} (k : ℕ) (π : Perm (Fin N))
    (x : EuclideanSpace ℂ (Tup m N)) :
    Matrix.toEuclideanLin (permOp π * youngSym m N k) x ∈ isotypic m N k := by
  unfold isotypic
  apply le_iSup (fun σ : Perm (Fin N) =>
    LinearMap.range (Matrix.toEuclideanLin (permOp σ * youngSym m N k * permOp σ⁻¹))) π
  refine ⟨Matrix.toEuclideanLin (permOp (m:=m) π) x, ?_⟩
  rw [← lin_pairing, mul_assoc _ (permOp π⁻¹), ← rep, inv_mul_cancel, rep_one, mul_one]

theorem in_shape (m n k : ℕ) :
    LinearMap.range (Matrix.toEuclideanLin (E m n * youngSym m (2*n) k * E m n)) ≤
      symSym m n ⊓ isotypic m (2*n) k := by
  rintro _ ⟨x,rfl⟩
  constructor
  · rw [mul_assoc, lin_pairing]
    exact ⟨_, rfl⟩
  · rw [lin_pairing]
    generalize Matrix.toEuclideanLin (E m n) x = z
    rw [expand_tensor, smul_mul_assoc, map_smul, LinearMap.smul_apply]
    apply Submodule.smul_mem
    simp only [Finset.sum_mul, map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun π _ => Submodule.sum_mem _ fun σ _ =>
      perm_shape k (paired π σ) z

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Equiv Finset

variable {N k : ℕ}

/-- Partition into the selected sites, the remaining first row, and the second row. -/
private lemma orbit {X Y : Finset (Fin N)}
    (hx : X ⊆ top N k) (hy : Y ⊆ top N k) (he : X.card = Y.card) :
    ∃ τ ∈ rowGroup N k, X.image τ = Y := by
  let D := top N k
  let c (Z : Finset (Fin N)) (i : Fin N) : Fin 3 := if i ∈ Z then 0 else if i ∈ D then 1 else 2
  have hx0 (Z : Finset (Fin N)) (i : Fin N) : c Z i = 0 ↔ i ∈ Z := by
    by_cases a : i ∈ Z <;> by_cases b : i ∈ D <;> simp [c,a,b]
  have hx1 (Z : Finset (Fin N)) (i : Fin N) : c Z i = 1 ↔ i ∈ D ∧ i ∉ Z := by
    by_cases a : i ∈ Z <;> by_cases b : i ∈ D <;> simp [c,a,b]
  have hx2 (Z : Finset (Fin N)) (hz : Z ⊆ D) (i : Fin N) : c Z i = 2 ↔ i ∉ D := by
    by_cases h : i ∈ Z
    · simp [c,h,hz h]
    by_cases a : i ∈ D <;> simp [c,h,a]
  have hc (Z : Finset (Fin N)) (hz : Z ⊆ D) (j : Fin 3) :
      Fintype.card {i // c Z i = j} =
        if j = 0 then Z.card else if j = 1 then D.card - Z.card else N - D.card := by
    rw [Fintype.card_subtype]
    fin_cases j
    · have h : univ.filter (fun i => c Z i = 0) = Z := by ext i; simp [hx0]
      simpa using congrArg Finset.card h
    · have h : univ.filter (fun i => c Z i = 1) = D \ Z := by ext i; simp [hx1]
      simpa [card_sdiff_of_subset hz] using congrArg Finset.card h
    · have h : univ.filter (fun i => c Z i = 2) = univ \ D := by ext i; simp [hx2 Z hz]
      simpa [card_sdiff_of_subset (subset_univ D)] using congrArg Finset.card h
  obtain ⟨τ,hτ⟩ := matchColors (c X) (c Y) (fun j => by rw [hc X hx,hc Y hy,he])
  have hmem (i : Fin N) : i ∈ D ↔ τ i ∈ D := by
    apply not_iff_not.mp
    rw [← hx2 X hx, hτ, hx2 Y hy]
  have hxy (i : Fin N) : i ∈ X ↔ τ i ∈ Y := by rw [← hx0 X,hτ,hx0 Y]
  refine ⟨τ,mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩,?_⟩
  · simpa [D,top] using (hmem i).symm
  ext i
  obtain ⟨a,rfl⟩ := τ.surjective i
  simp only [mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  exact hxy a

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Equiv Finset

variable {N k : ℕ}

lemma row_closure {σ τ : Perm (Fin N)} (hs : σ ∈ rowGroup N k) (ht : τ ∈ rowGroup N k) :
    σ * τ ∈ rowGroup N k := by
  simp only [rowGroup, mem_filter, mem_univ,true_and] at hs ht ⊢
  intro i
  rw [Perm.mul_apply,hs,ht]

lemma row_sym {σ : Perm (Fin N)} (h : σ ∈ rowGroup N k) :
    σ⁻¹ ∈ rowGroup N k := by
  simp only [rowGroup,mem_filter,mem_univ,true_and] at h ⊢
  intro i
  simpa using (h (σ⁻¹ i)).symm

lemma image_on_row {σ : Perm (Fin N)} (h : σ ∈ rowGroup N k)
    {r : ℕ} {U : Finset (Fin N)} (hu : U ∈ (top N k).powersetCard r) :
    U.image σ ∈ (top N k).powersetCard r := by
  rw [mem_powersetCard] at hu ⊢
  refine ⟨?_,(card_image_of_injective _ σ.injective).trans hu.2⟩
  rintro _ hi
  obtain ⟨i,hui,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp h).2 i).mpr (mem_filter.mp (hu.1 hui)).2⟩

theorem uniform {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Finset (Fin N)} (hu : U ∈ (top N k).powersetCard r)
    (g : Finset (Fin N) → V) :
    (∑ τ ∈ rowGroup N k, g (U.image τ)) =
      (((rowGroup N k).card : ℂ) / ((N-k).choose r : ℂ)) •
        ∑ X ∈ (top N k).powersetCard r, g X := by
  let H := rowGroup N k
  let L := (top N k).powersetCard r
  have ht (X : Finset (Fin N)) (hx : X ∈ L) :
      (∑ τ ∈ H, g (X.image τ)) = ∑ τ ∈ H, g (U.image τ) := by
    have h1 := mem_powersetCard.mp hu
    have h2 := mem_powersetCard.mp hx
    obtain ⟨σ,hs,he⟩ := orbit h1.1 h2.1 (h1.2.trans h2.2.symm)
    refine sum_nbij' (· * σ) (· * σ⁻¹)
      (fun _ h => row_closure h hs) (fun _ h => row_closure h (row_sym hs))
      (by intros; simp) (by intros; simp) ?_
    intro τ _
    rw [← he,image_image]
    rfl
  have hr (τ : Perm (Fin N)) (h : τ ∈ H) :
      (∑ X ∈ L, g (X.image τ)) = ∑ X ∈ L, g X := by
    refine sum_nbij' (fun X => X.image τ) (fun X => X.image ⇑τ⁻¹)
      (fun _ x => image_on_row h x) (fun _ x => image_on_row (row_sym h) x) ?_ ?_ (by intros; rfl)
    · intro X _
      rw [image_image]; simp
    · intro X _
      rw [image_image]; simp
  have hx : (L.card : ℂ) • (∑ τ ∈ H, g (U.image τ)) =
      (H.card : ℂ) • ∑ X ∈ L, g X := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sum_const, ← sum_const]
    calc
      _ = ∑ X ∈ L, ∑ τ ∈ H, g (X.image τ) := (sum_congr rfl ht).symm
      _ = _ := by rw [sum_comm]; exact sum_congr rfl hr
  have hp : (L.card : ℂ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (show L.Nonempty from ⟨U,hu⟩)).ne'
  have he : L.card = (N-k).choose r := by unfold L; rw [card_powersetCard,card_top]
  rw [← he, div_eq_inv_mul, mul_smul, ← hx,inv_smul_smul₀ hp]
end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

open Equiv

variable {n k : ℕ}

private def crossing (π : Perm (Fin (2*n))) :=
  (first n).filter (fun i => n ≤ (π i).val)

private def topBoxes (n k : ℕ) :=
  (Finset.univ : Finset (Fin (2*n))).filter (fun i => i.val < k)

private lemma box_card (hk : k ≤ n) : (topBoxes n k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simpa [topBoxes] using hi
  · exact fun i _ j _ e => Fin.ext e
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    exact ⟨⟨t, by omega⟩, by simpa [topBoxes] using ht', rfl⟩

/-- Each image is in the same box or the opposite box of the same column. -/
private lemma col_choice (_hk : k ≤ n) {π : Perm (Fin (2*n))}
    (hπ : π ∈ colGroup (2*n) k) (i : Fin (2*n)) :
    (π i).val = i.val ∨
      (i.val < k ∧ (π i).val = 2*n-k+i.val) ∨
      (2*n-k ≤ i.val ∧ (π i).val = i.val-(2*n-k)) := by
  have h := (Finset.mem_filter.mp hπ).2 i
  unfold colIdx at h
  split_ifs at h <;> omega

lemma col_forward (hk : k ≤ n) {π : Perm (Fin (2*n))}
    (hπ : π ∈ colGroup (2*n) k) (i : Fin (2*n)) (hi : i.val < n) :
    n ≤ (π i).val ↔ 2*n-k ≤ (π i).val := by
  have := col_choice hk hπ i
  omega

private lemma cross_subset (hk : k ≤ n) {π : Perm (Fin (2*n))}
    (hπ : π ∈ colGroup (2*n) k) : crossing π ⊆ topBoxes n k := by
  intro i hi
  simp only [crossing, first, topBoxes, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have := col_choice hk hπ i
  omega

lemma col_level (hk : k ≤ n) {π : Perm (Fin (2*n))}
    (hπ : π ∈ colGroup (2*n) k) : level n π ≤ k :=
  (Finset.card_le_card (cross_subset hk hπ)).trans_eq (box_card hk)

/-- In a two-box column the image of the upper box fixes the lower one. -/
private lemma cross_injective (hk : k ≤ n) {π τ : Perm (Fin (2*n))}
    (hπ : π ∈ colGroup (2*n) k) (hτ : τ ∈ colGroup (2*n) k)
    (h : crossing π = crossing τ) : π = τ := by
  have front (i : Fin (2*n)) (hi : i.val < n) : (π i).val = (τ i).val := by
    have e : i ∈ crossing π ↔ i ∈ crossing τ := by rw [h]
    simp only [crossing, first, Finset.mem_filter, Finset.mem_univ, hi, true_and] at e
    have h₁ := col_choice hk hπ i
    have h₂ := col_choice hk hτ i
    omega
  ext i
  have h₁ := col_choice hk hπ i
  have h₂ := col_choice hk hτ i
  by_cases hsmall : i.val < n
  · exact front i hsmall
  by_cases hbig : 2*n-k ≤ i.val
  · let j : Fin (2*n) := ⟨i.val-(2*n-k), by omega⟩
    have hj : j.val = i.val-(2*n-k) := rfl
    have same := front j (by omega)
    have hc := col_choice hk hπ j
    have ne : i ≠ j := by intro e; have := congrArg Fin.val e; omega
    have ne₁ : (π i).val ≠ (π j).val := fun e => ne (π.injective (Fin.ext e))
    have ne₂ : (τ i).val ≠ (τ j).val := fun e => ne (τ.injective (Fin.ext e))
    omega
  · omega

/-- Insert the exchange of the two boxes of a previously fixed column. -/
private lemma realize (hk : k ≤ n) (D : Finset (Fin (2*n))) (hD : D ⊆ topBoxes n k) :
    ∃ π ∈ colGroup (2*n) k, crossing π = D ∧
      ((Perm.sign π : ℤ) : ℂ) = (-1:ℂ)^D.card := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨1, by simp [colGroup], ?_, by simp⟩
    ext i
    simp only [crossing, first, Finset.mem_filter, Finset.mem_univ, true_and]
    simp
  | @insert a D ha ih =>
    have ha' : a.val < k := by
      simpa [topBoxes] using hD (Finset.mem_insert_self a D)
    obtain ⟨π,hπ,hcross,hsign⟩ := ih (fun i hi => hD (Finset.mem_insert_of_mem hi))
    let b : Fin (2*n) := ⟨2*n-k+a.val, by omega⟩
    have hb : b.val = 2*n-k+a.val := rfl
    have ne : a ≠ b := by intro e; have := congrArg Fin.val e; omega
    have c : colIdx (2*n) k a = colIdx (2*n) k b := by
      unfold colIdx
      split_ifs <;> omega
    have hfix : (π a).val = a.val := by
      have hnot : a ∉ crossing π := by rwa [hcross]
      simp only [crossing, first, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have := col_choice hk hπ a
      omega
    have hnext : n ≤ (π b).val := by
      have diff : (π a).val ≠ (π b).val := fun e => ne (π.injective (Fin.ext e))
      have := col_choice hk hπ b
      omega
    refine ⟨π * swap a b, ?_, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
      rw [Perm.mul_apply, (Finset.mem_filter.mp hπ).2]
      by_cases ha₁ : x = a
      · rw [ha₁, swap_apply_left, c]
      by_cases hb₁ : x = b
      · rw [hb₁, swap_apply_right, c]
      rw [swap_apply_of_ne_of_ne ha₁ hb₁]
    · rw [← hcross]
      ext i
      simp only [crossing, first, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rw [Perm.mul_apply]
      by_cases ia : i = a
      · rw [ia, swap_apply_left]
        omega
      by_cases ib : i = b
      · subst i
        simp [show ¬b.val < n by omega, ne.symm]
      rw [swap_apply_of_ne_of_ne ia ib]
      simp [ia]
    · rw [map_mul, Perm.sign_swap ne, Units.val_mul, Int.cast_mul, hsign,
        Finset.card_insert_of_notMem ha, pow_succ]
      simp

lemma col_sign (hk : k ≤ n) {π : Perm (Fin (2*n))}
    (hπ : π ∈ colGroup (2*n) k) :
    ((Perm.sign π : ℤ) : ℂ) = (-1:ℂ)^(level n π) := by
  obtain ⟨τ,hτ,e,h⟩ := realize hk _ (cross_subset hk hπ)
  rw [cross_injective hk hτ hπ e] at h
  exact h

/-- Each of the k nonsingleton columns contributes one independent flip.
    The level is the number of flipped columns, including the empty choice. -/
theorem col_count (n k : ℕ) (hk : k ≤ n) {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : ℕ → V) :
    (∑ π ∈ colGroup (2*n) k, ((Perm.sign π : ℤ) : ℂ) • f (level n π)) =
      ∑ s ∈ Finset.range (k+1), ((k.choose s : ℂ) * (-1:ℂ)^s) • f s := by
  let D := topBoxes n k
  have hcard : D.card = k := box_card hk
  let w (s : ℕ) := (-1:ℂ)^s • f s
  calc
    _ = ∑ U ∈ D.powerset, w U.card := by
      apply Finset.sum_bij (fun π _ => crossing π)
      · exact fun _ hπ => Finset.mem_powerset.mpr (cross_subset hk hπ)
      · exact fun _ hπ _ hτ e => cross_injective hk hπ hτ e
      · intro U hU
        obtain ⟨π,hπ,e,_⟩ := realize hk U (Finset.mem_powerset.mp hU)
        exact ⟨π,hπ,e⟩
      · intro π hπ
        rw [col_sign hk hπ]
        rfl
    _ = ∑ U ∈ D.powerset, ∑ s ∈ Finset.range (k+1),
        if U.card = s then w s else 0 := by
      refine Finset.sum_congr rfl fun U hU => ?_
      have h : U.card ≤ k := (Finset.card_le_card (Finset.mem_powerset.mp hU)).trans_eq hcard
      simp [Finset.mem_range, Nat.lt_succ_of_le h]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h : D.powerset.filter (fun U => U.card = s) = D.powersetCard s := by
        ext U
        simp
      rw [← Finset.sum_filter, h, Finset.sum_const, Finset.card_powersetCard, hcard,
        ← Nat.cast_smul_eq_nsmul ℂ, mul_smul]

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

/-- The index records how many elements of F were omitted by X. Split
X into elements inside F and outside it, retaining the exact two sizes. -/
theorem hyper {α V : Type} [DecidableEq α] [AddCommGroup V] [Module ℂ V]
    {n k s : ℕ} (hk : k ≤ n) (hs : s ≤ k) (F D : Finset α) (hF : F.card = n)
    (hD : D.card = 2*n-k) (hsub : F ⊆ D) (f : ℕ → V) :
    (∑ X ∈ D.powersetCard (n-s), f (n - (X ∩ F).card)) =
      ∑ q ∈ Finset.Icc s n, ((n.choose q : ℂ) * ((n-k).choose (q-s) : ℂ)) • f q := by
  have hd : (D \ F).card = n-k := by
    rw [Finset.card_sdiff_of_subset hsub, hD, hF]
    omega
  have join (X : Finset α) : X ∩ F ∪ (X \ F) = X := by
    ext
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  let parts (q : ℕ) := (F.powersetCard (n-q)) ×ˢ ((D \ F).powersetCard (q-s))
  calc
    _ = ∑ q ∈ Finset.Icc s n, ∑ _Y ∈ parts q, f q := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun X _ => ⟨n - (X ∩ F).card, X ∩ F, X \ F⟩) ?_ ?_ ?_ ?_
      · intro X hx
        obtain ⟨hxD, hc⟩ := Finset.mem_powersetCard.mp hx
        have hl : (X ∩ F).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
        have hsD : X \ F ⊆ D \ F := by
          intro x e
          exact Finset.mem_sdiff.mpr ⟨hxD (Finset.mem_sdiff.mp e).1, (Finset.mem_sdiff.mp e).2⟩
        have he : (X ∩ F).card + (X \ F).card = X.card := by
          have hdis : Disjoint (X ∩ F) (X \ F) := Finset.disjoint_left.mpr fun _ ha hb =>
            (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2
          rw [← Finset.card_union_of_disjoint hdis, join]
        simp only [Finset.mem_sigma, Finset.mem_Icc, parts, Finset.mem_product,
          Finset.mem_powersetCard]
        exact ⟨⟨by omega, by omega⟩, ⟨Finset.inter_subset_right, by omega⟩, hsD, by omega⟩
      · intro X _ Y _ e
        have h := congrArg (fun p : Σ _q : ℕ, Finset α × Finset α => p.2.1 ∪ p.2.2) e
        change X ∩ F ∪ (X \ F) = Y ∩ F ∪ (Y \ F) at h
        simpa only [join] using h
      · rintro ⟨q,A,B⟩ e
        simp only [Finset.mem_sigma, Finset.mem_Icc, parts, Finset.mem_product,
          Finset.mem_powersetCard] at e
        obtain ⟨⟨hsq, hqn⟩, ⟨ha, hca⟩, hb, hcb⟩ := e
        have hdis : Disjoint A B := Finset.disjoint_left.mpr fun _ x y =>
          (Finset.mem_sdiff.mp (hb y)).2 (ha x)
        have hints : (A ∪ B) ∩ F = A := by
          ext x
          rw [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun h => h.1.elim id fun y =>
            ((Finset.mem_sdiff.mp (hb y)).2 h.2).elim, fun y => ⟨Or.inl y, ha y⟩⟩
        have hdiff : (A ∪ B) \ F = B := by
          ext x
          rw [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun h => h.1.resolve_left fun y => h.2 (ha y),
            fun y => ⟨Or.inr y, (Finset.mem_sdiff.mp (hb y)).2⟩⟩
        refine ⟨A ∪ B, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          exact (Finset.mem_union.mp hx).elim (fun y => hsub (ha y)) fun y =>
            (Finset.mem_sdiff.mp (hb y)).1
        · rw [Finset.card_union_of_disjoint hdis, hca, hcb]
          omega
        · simp only [hints, hdiff, hca, Nat.sub_sub_self hqn]
      · intro X _
        rfl
    _ = _ := by
      refine Finset.sum_congr rfl fun q hq => ?_
      unfold parts
      rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
        Finset.card_powersetCard, hF, hd, Nat.choose_symm (Finset.mem_Icc.mp hq).2,
        ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_mul]

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

def beta (n s t : ℕ) : ℚ :=
  (((n-s).factorial : ℚ) * ((n-t).factorial : ℚ)) / ((2*n-s-t+1).factorial : ℚ)

private def weight (a b : ℕ) : ℚ :=
  (a.factorial : ℚ) * b.factorial / (a+b+1).factorial

private lemma beta_weight {n s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) :
    beta n s t = weight (n-s) (n-t) := by
  unfold beta weight
  rw [show 2*n-s-t=n-s+(n-t) by omega]

private lemma step (a b : ℕ) :
    ((a : ℚ) + b + 2) * weight a (b+1) = ((b : ℚ) + 1) * weight a b := by
  unfold weight
  rw [← Nat.add_assoc a b 1, Nat.factorial_succ (a+b+1), Nat.factorial_succ b]
  push_cast
  have hd : 0 < ((a+b+1).factorial : ℚ) := by positivity
  field_simp
  ring

private lemma split_weight (a b : ℕ) :
    weight a (b+1) = weight a b - weight (a+1) b := by
  unfold weight
  rw [← Nat.add_assoc a b 1, show a+1+b = a+b+1 by omega,
    Nat.factorial_succ (a+b+1), Nat.factorial_succ b, Nat.factorial_succ a]
  push_cast
  have hd : 0 < ((a+b+1).factorial : ℚ) := by positivity
  field_simp
  ring

private lemma height {n s t : ℕ} (h : s+t ≤ n) :
    (2*(n:ℚ)-s-t+1) * beta n s t =
      ((n:ℚ)-t) * beta n s (t+1) + if t=n then 1 else 0 := by
  by_cases e : t = n
  · subst t
    have es : s = 0 := by omega
    subst s
    rw [beta_weight (Nat.zero_le n) le_rfl]
    simp [weight, Nat.factorial_succ]
    field_simp
    ring
  have hs : s ≤ n := by omega
  have ht : t+1 ≤ n := by omega
  rw [if_neg e, add_zero, beta_weight hs (Nat.le_of_succ_le ht), beta_weight hs ht,
    show n-t=n-(t+1)+1 by omega]
  simpa only [Nat.cast_sub hs, Nat.cast_sub ht, Nat.cast_add, Nat.cast_one,
    show (n:ℚ)-s+(n-((t:ℚ)+1))+2 = 2*n-s-t+1 by ring,
    show (n:ℚ)-((t:ℚ)+1)+1 = n-t by ring] using step (n-s) (n-(t+1))

private lemma beta_across {n s t : ℕ} (h : s+t ≤ n) :
    (s:ℚ) * beta n s t =
    s * (beta n s (t+1) - beta n (s-1) (t+1)) := by
  by_cases e : s=0
  · simp [e]
  have hs : s ≤ n := by omega
  have ht : t+1 ≤ n := by omega
  rw [beta_weight hs (Nat.le_of_succ_le ht), beta_weight hs ht,
    beta_weight (show s-1 ≤ n by omega) ht, show n-t=n-(t+1)+1 by omega,
    show n-(s-1)=n-s+1 by omega, split_weight]

/-- Adjacent terms cancel, with zero boundary values at both ends. -/
private lemma telescope (N : ℕ) (c f : ℕ → ℚ) (e : ℚ)
    (hc : ∀ i < N, c (i+1) * ((i:ℚ)+1) = e * c i * ((N:ℚ)-i)) :
    (∑ i ∈ Finset.range (N+1), c i * ((i:ℚ)*f i - e * (N-i) * f (i+1))) = 0 := by
  calc
    _ = ∑ i ∈ Finset.range (N+1),
        (c i * i * f i - e * c i * ((N:ℚ)-i) * f (i+1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.sum_range_succ _ N]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, sub_self, Nat.cast_add, Nat.cast_one]
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun i hi => by rw [hc i (Finset.mem_range.mp hi)]

private lemma shift_binom (N i : ℕ) (hi : i < N) :
    (N.choose (i+1) : ℚ) * ((i:ℚ)+1) = N.choose i * ((N:ℚ)-i) := by
  rw [← Nat.cast_sub hi.le]
  exact_mod_cast Nat.choose_succ_right_eq N i

private def horiz (n q s t : ℕ) : ℚ :=
  (s:ℚ) * beta n (s-1) (t+1) + ((q:ℚ)-s) * beta n s (t+1)

private def vert (n q s t : ℕ) : ℚ :=
  (t:ℚ) * beta n s t - (((n-q:ℕ):ℚ)-t) * beta n s (t+1)

private lemma split_term (n q s t : ℕ) (hq : q ≤ n) (hs : s ≤ q) (ht : t ≤ n-q) :
    (2*(n:ℚ)-2*s-2*t+1) * beta n s t =
      horiz n q s t - vert n q s t + if t=n then 1 else 0 := by
  have h : s+t ≤ n := by omega
  unfold horiz vert
  rw [Nat.cast_sub hq]
  linear_combination height h - beta_across h

private lemma horizontal (n q t : ℕ) :
    (∑ s ∈ Finset.range (q+1), (-1:ℚ)^s * q.choose s * horiz n q s t) = 0 := by
  have h := telescope q (fun i => (-1:ℚ)^i * q.choose i)
    (fun i => beta n (i-1) (t+1)) (-1) (by
      intro i hi
      rw [pow_succ, mul_assoc (_ * _), shift_binom q i hi]
      ring)
  simpa only [horiz, Nat.add_sub_cancel, neg_mul, one_mul, sub_neg_eq_add] using h

private lemma vertical (n q s : ℕ) :
    (∑ t ∈ Finset.range (n-q+1), ((n-q).choose t:ℚ) * vert n q s t) = 0 := by
  have h := telescope (n-q) (fun i => ((n-q).choose i:ℚ))
    (fun i => beta n s i) 1 (by intro i hi; rw [one_mul, shift_binom _ i hi])
  simpa [vert] using h

/-- The interior differences cancel in the two coordinate directions.
    The top boundary t=n is present only for q=0, s=0. -/
theorem cancel (n q : ℕ) (hq : q ≤ n) :
    (∑ s ∈ Finset.range (q+1), ∑ t ∈ Finset.range (n-q+1),
      (-1:ℚ)^s * (q.choose s : ℚ) * ((n-q).choose t : ℚ) *
        ((2*(n:ℚ)-2*s-2*t+1) * beta n s t)) = if q=0 then 1 else 0 := by
  let a (s : ℕ) := (-1:ℚ)^s * q.choose s
  let b (t : ℕ) := ((n-q).choose t : ℚ)
  let F (g : ℕ → ℕ → ℚ) :=
    ∑ s ∈ Finset.range (q+1), ∑ t ∈ Finset.range (n-q+1), a s * b t * g s t
  have hh : F (horiz n q) = 0 := by
    unfold F
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    intro t _
    calc
      _ = b t * ∑ s ∈ Finset.range (q+1), a s * horiz n q s t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ s ∈ Finset.range (q+1), a s * horiz n q s t) = 0
                         from horizontal n q t, mul_zero]
  have hv : F (vert n q) = 0 := by
    unfold F
    refine Finset.sum_eq_zero ?_
    intro s _
    calc
      _ = a s * ∑ t ∈ Finset.range (n-q+1), b t * vert n q s t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [show (∑ t ∈ Finset.range (n-q+1), b t * vert n q s t) = 0
                         from vertical n q s, mul_zero]
  have hb : F (fun _ t => if t=n then 1 else 0) = if q=0 then 1 else 0 := by
    unfold F
    by_cases h : q = 0
    · subst q
      simp [a, b, mul_ite]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t ht => ?_
      have := Finset.mem_range.mp ht
      simp only [if_neg (show t ≠ n by omega), mul_zero]
  calc
    _ = F (horiz n q) - F (vert n q) + F (fun _ t => if t=n then 1 else 0) := by
      unfold F
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [split_term n q s t hq (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
        (Nat.le_of_lt_succ (Finset.mem_range.mp ht))]
      change a s * b t * _ = _
      rw [mul_add, mul_sub]
    _ = _ := by rw [hh, hv, hb, sub_zero, zero_add]

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young



private theorem chooseQ (a b : ℕ) (h : b ≤ a) :
    (a.choose b : ℚ) = (a.factorial : ℚ) / (b.factorial * ((a-b).factorial : ℚ)) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private theorem coeffTerm (n q s t : ℕ) (hq : q ≤ n) (hs : s ≤ q) (ht : t ≤ n - q) :
    (2*(n:ℚ) - 2*↑(s+t) + 1) / (2*(n:ℚ) - ↑(s+t) + 1) *
      (n.choose (s+t) : ℚ) * (n.choose q : ℚ) *
      ((-1 : ℚ) ^ (s+t-t) * (((s+t).choose t : ℚ) * ((n-(s+t)).choose (t+q-(s+t)) : ℚ)) /
        ((2*n-(s+t)).choose (n-t) : ℚ)) =
    (n.choose q : ℚ)^2 *
      ((-1:ℚ)^s * (q.choose s : ℚ) * ((n-q).choose t : ℚ) *
        ((2*(n:ℚ)-2*s-2*t+1) * beta n s t)) := by
  rw [Nat.add_sub_cancel, show t+q-(s+t) = q-s by omega,
    chooseQ n (s+t) (by omega), chooseQ n q hq,
    chooseQ (s+t) t (by omega), chooseQ (n-(s+t)) (q-s) (by omega),
    chooseQ (2*n-(s+t)) (n-t) (by omega), chooseQ q s hs, chooseQ (n-q) t ht,
    Nat.add_sub_cancel, show n-(s+t)-(q-s) = n-q-t by omega,
    show 2*n-(s+t)-(n-t) = n-s by omega, beta,
    show 2*n-s-t = 2*n-(s+t) by omega, Nat.factorial_succ]
  have hc : s+t ≤ 2*n := by omega
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hc, Nat.cast_ofNat]
  have hx : 0 < 2*(n:ℚ) - (s + (t:ℚ)) + 1 := by
    have : (s:ℚ)+t ≤ 2*n := by exact_mod_cast hc
    linarith
  field_simp
  ring

private theorem coeffRect (n q : ℕ) (hq : q ≤ n)
    (f : ℕ → ℕ → ℚ) (g : ℕ → ℕ → ℚ)
    (h : ∀ s t, s ≤ q → t ≤ n-q → f (s+t) t = g s t) :
    (∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.Icc (k-q) (min k (n-q)), f k l) =
      ∑ s ∈ Finset.range (q+1), ∑ t ∈ Finset.range (n-q+1), g s t := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => ⟨p.1+p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨s,t⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at *
    omega
  · rintro ⟨s,t⟩ _ ⟨s',t'⟩ _ e
    have et : t = t' := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) e
    have es : s+t = s'+t' := congrArg Sigma.fst e
    obtain rfl : s=s' := by omega
    obtain rfl : t=t' := et
    rfl
  · rintro ⟨k,l⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
    refine ⟨⟨k-l,l⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · change (⟨k-l+l, l⟩ : Σ _ : ℕ, ℕ) = ⟨k,l⟩
      rw [Nat.sub_add_cancel (by omega : l ≤ k)]
  · rintro ⟨s,t⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact (h s t (by omega) (by omega)).symm

theorem reindex (n q : ℕ) (hq : q ≤ n) :
    (∑ k ∈ Finset.range (n+1), PhotonicLXEB.swapCoeff n k q) =
      (n.choose q : ℚ)^2 * (∑ s ∈ Finset.range (q+1), ∑ t ∈ Finset.range (n-q+1),
        (-1:ℚ)^s * (q.choose s : ℚ) * ((n-q).choose t : ℚ) *
          ((2*(n:ℚ)-2*s-2*t+1) * beta n s t)) := by
  simp only [swapCoeff, Finset.mul_sum]
  exact coeffRect n q hq _ _ (coeffTerm n q · · hq)

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

open Equiv Finset

private lemma first_size (n : ℕ) : (first n).card = n := by
  have h := card_top (2*n) n
  simpa only [top, first, show 2*n-n = n by omega] using h

/-- The entries of the first half either stay in that half or cross to the second. -/
private lemma kept {n : ℕ} (π : Perm (Fin (2*n))) :
    ((first n).image π ∩ first n).card + level n π = n := by
  have h : (first n).image π ∩ first n =
      ((first n).filter (fun i => ¬ n ≤ (π i).val)).image π := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj₁, hj₂⟩ := mem_inter.mp hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj₁
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,not_le.mpr (mem_filter.mp hj₂).2⟩,rfl⟩
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hi₁,hi₂⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨mem_image_of_mem π hi₁,mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hi₂⟩⟩
  rw [h, card_image_of_injective _ π.injective, add_comm, level,
      card_filter_add_card_filter_not, first_size]

theorem row_count (n k : ℕ) (hk : k ≤ n) {π : Perm (Fin (2*n))}
    (hπ : π ∈ colGroup (2*n) k) {V : Type} [AddCommGroup V] [Module ℂ V] (f : ℕ → V) :
    let s := level n π
    (∑ τ ∈ rowGroup (2*n) k, f (level n (τ*π))) =
      (((rowGroup (2*n) k).card : ℂ) / ((2*n-k).choose (n-s) : ℂ)) •
        ∑ q ∈ Finset.Icc s n, ((n.choose q : ℂ) * ((n-k).choose (q-s) : ℂ)) • f q := by
  let U := (first n).image π ∩ first n
  have sub : first n ⊆ top (2*n) k := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hu : U ∈ (top (2*n) k).powersetCard (n-level n π) := by
    refine mem_powersetCard.mpr ⟨Subset.trans inter_subset_right sub, ?_⟩
    unfold U
    have := kept π
    omega
  have hem (τ : Perm (Fin (2*n))) (hτ : τ ∈ rowGroup (2*n) k) :
      U.image τ ∩ first n = (first n).image (τ * π) ∩ first n := by
    ext j
    constructor
    · intro hj
      obtain ⟨hj₁, hj₂⟩ := mem_inter.mp hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj₁
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp ha).1
      exact mem_inter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,hj₂⟩
    · intro hj
      obtain ⟨hj₁, hj₂⟩ := mem_inter.mp hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj₁
      have htop : (π i).val < 2*n-k :=
        ((mem_filter.mp hτ).2 (π i)).mp (mem_filter.mp (sub hj₂)).2
      have hleft : π i ∈ first n := mem_filter.mpr ⟨mem_univ _,
        lt_of_not_ge (fun h => (not_le.mpr htop) ((col_forward hk hπ i (mem_filter.mp hi).2).mp h))⟩
      exact mem_inter.mpr ⟨mem_image.mpr ⟨π i,mem_inter.mpr ⟨mem_image_of_mem π hi,hleft⟩,rfl⟩,hj₂⟩
  let g := fun X : Finset (Fin (2*n)) => f (n - (X ∩ first n).card)
  calc
    _ = ∑ τ ∈ rowGroup (2*n) k, g (U.image τ) := by
      refine sum_congr rfl fun τ hτ => ?_
      unfold g
      rw [hem τ hτ]
      congr 1
      have := kept (τ * π)
      omega
    _ = _ := by
      rw [uniform hu g]
      unfold g
      rw [hyper hk (col_level hk hπ) (first n) (top (2*n) k)
        (first_size n) (card_top _ _) sub f]

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

noncomputable def lead (n k : ℕ) : ℂ :=
  (2 * (n:ℂ) - 2*k + 1) / (2*(n:ℂ)-k+1) * (n.choose k : ℂ)

variable {V : Type} [AddCommGroup V]

private theorem join_sums (n k : ℕ) (hk : k ≤ n) (a b : ℕ → ℕ → V)
    (he : ∀ s q, s ≤ k → s ≤ q → q ≤ n-k+s → a q (k-s) = b s q)
    (hz : ∀ s q, s ≤ k → n-k+s < q → q ≤ n → b s q = 0) :
    (∑ q ∈ Finset.range (n+1), ∑ l ∈ Finset.Icc (k-q) (min k (n-q)), a q l) =
      ∑ s ∈ Finset.range (k+1), ∑ q ∈ Finset.Icc s n, b s q := by
  calc
    _ = ∑ s ∈ Finset.range (k+1), ∑ q ∈ Finset.Icc s (n-k+s), b s q := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      symm
      refine Finset.sum_bij (fun p _ => ⟨p.2, k-p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨s,q⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h ⊢
        omega
      · rintro ⟨s,q⟩ h ⟨s',q'⟩ h' e
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h h'
        have eq : q = q' := congrArg Sigma.fst e
        have es : k-s = k-s' := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) e
        obtain rfl : s = s' := by omega
        obtain rfl : q = q' := eq
        rfl
      · rintro ⟨q,l⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h
        refine ⟨⟨k-l,q⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
          omega
        · change (⟨q, k-(k-l)⟩ : Σ _ : ℕ, ℕ) = ⟨q,l⟩
          rw [Nat.sub_sub_self (by omega : l ≤ k)]
      · rintro ⟨s,q⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at h
        exact (he s q (by omega) h.2.1 h.2.2).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [Finset.mem_range] at hs
      refine Finset.sum_subset ?_ ?_
      · intro q h
        simp only [Finset.mem_Icc] at h ⊢
        omega
      · intro q h hn
        simp only [Finset.mem_Icc] at h hn
        exact hz s q (by omega) (by omega) h.2

variable [Module ℂ V]

theorem join_coeff (n k : ℕ) (hk : k ≤ n) (f : ℕ → V) :
    (∑ q ∈ Finset.range (n+1), ((swapCoeff n k q : ℚ) : ℂ) • f q) =
      lead n k • ∑ s ∈ Finset.range (k+1), ((k.choose s : ℂ) * (-1:ℂ)^s) •
        ((((2*n-k).choose (n-s) : ℂ)⁻¹) • ∑ q ∈ Finset.Icc s n,
          ((n.choose q : ℂ) * ((n-k).choose (q-s) : ℂ)) • f q) := by
  unfold swapCoeff
  push_cast
  simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  apply join_sums n k hk
  · intro s q hs hsq hq
    rw [Nat.sub_sub_self hs, Nat.choose_symm hs,
      show k-s+q-k = q-s by omega,
      show n-(k-s) = 2*n-k-(n-s) by omega, Nat.choose_symm (show n-s ≤ 2*n-k by omega)]
    unfold lead
    congr 1
    ring
  · intro s q hs hlt hq
    rw [Nat.choose_eq_zero_of_lt (show n-k < q-s by omega)]
    simp

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Equiv

noncomputable def pieces (m n k : ℕ) : Op m (2*n) :=
  ∑ q ∈ Finset.range (n+1), ((swapCoeff n k q : ℚ):ℂ) • bswap m n q

/-- The coefficients give a resolution of the identity on the supported space. -/
theorem partition (m n : ℕ) : (∑ k ∈ Finset.range (n+1), pieces m n k) = E m n := by
  unfold pieces
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [← Finset.sum_smul, ← Rat.cast_sum, reindex n 0 (by omega), cancel n 0 (by omega)]
    simp [zero_swap]
  · intro q hq hne
    have h : q ≤ n := by simpa using Finset.mem_range.mp hq
    rw [← Finset.sum_smul, ← Rat.cast_sum, reindex n q h, cancel n q h]
    simp [hne]

noncomputable def byLevel (m n k s : ℕ) : Op m (2*n) :=
  (((2*n-k).choose (n-s) : ℂ)⁻¹) •
    ∑ q ∈ Finset.Icc s n, ((n.choose q : ℂ) * ((n-k).choose (q-s) : ℂ)) • bswap m n q

theorem compressed (m n k : ℕ) (hk : k ≤ n) :
    E m n * youngSym m (2*n) k * E m n =
      ((rowGroup (2*n) k).card : ℂ) • ∑ s ∈ Finset.range (k+1),
        ((k.choose s : ℂ) * (-1:ℂ)^s) • byLevel m n k s := by
  rw [← col_count n k hk (byLevel m n k), Finset.smul_sum]
  unfold youngSym
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro π hπ
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_comm ((rowGroup (2*n) k).card : ℂ)]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  simp only [← rep, project_perm]
  have hc := row_count n k hk hπ (bswap m n)
  dsimp only at hc
  rw [hc, div_eq_mul_inv, mul_smul]
  rfl

theorem pieces_range (m n k : ℕ) (hk : k ≤ n) :
    LinearMap.range (Matrix.toEuclideanLin (pieces m n k)) ≤
      symSym m n ⊓ isotypic m (2*n) k := by
  have hnz : ((rowGroup (2*n) k).card : ℂ) ≠ 0 := by
    have hm : (1 : Perm (Fin (2*n))) ∈ rowGroup (2*n) k := by simp [rowGroup]
    exact_mod_cast (Finset.card_pos.mpr ⟨_,hm⟩).ne'
  have he : pieces m n k = (lead n k * ((rowGroup (2*n) k).card : ℂ)⁻¹) •
      (E m n * youngSym m (2*n) k * E m n) := by
    rw [pieces, join_coeff n k hk (bswap m n), compressed m n k hk, mul_smul, inv_smul_smul₀ hnz]
    rfl
  rintro _ ⟨x,rfl⟩
  rw [he, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (in_shape m n k ⟨x,rfl⟩)

theorem identified (m n k : ℕ) (hk : k ≤ n) : youngProj m n k = pieces m n k :=
  (characterize (pieces m n) (pieces_range m n) (partition m n)
    (fun i hi x hx => iso_eigen (by omega) x hx) k hk).symm

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

/-- Complementing the crossing number exchanges the two choices in each column. -/
theorem parity (n k q : ℕ) (hk : k ≤ n) (hq : q ≤ n) :
    swapCoeff n k (n-q) = (-1:ℚ)^k * swapCoeff n k q := by
  unfold swapCoeff
  rw [Nat.choose_symm hq, Nat.sub_sub_self hq, mul_left_comm ((-1:ℚ)^k)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun l _ => k-l) ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_Icc] at hl ⊢
    omega
  · intro l hl l' hl' e
    simp only [Finset.mem_Icc] at hl hl'
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨k-j, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    have hlk : l ≤ k := by omega
    have hsgn : (-1:ℚ)^k * (-1:ℚ)^l = (-1:ℚ)^(k-l) := by
      rw [← pow_add, show k+l = k-l+2*l by omega, pow_add, pow_mul]
      norm_num
    rw [Nat.sub_sub_self hlk, Nat.choose_symm hlk,
      show k-l+q-k = n-k-(l+(n-q)-k) by omega,
      Nat.choose_symm (show l+(n-q)-k ≤ n-k by omega),
      show n-(k-l) = 2*n-k-(n-l) by omega, Nat.choose_symm (show n-l ≤ 2*n-k by omega),
      ← hsgn]
    ring

theorem odd_zero (n k : ℕ) (hk : k ≤ n) (hodd : Odd k) (f : ℕ → ℂ)
    (h : ∀ q ≤ n, f (n-q) = f q) :
    (∑ q ∈ Finset.range (n+1), ((swapCoeff n k q:ℚ):ℂ) * f q) = 0 := by
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  rw [mul_zero, two_mul, ← sub_neg_eq_add, sub_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun q _ => n-q) ?_ ?_ ?_ ?_
  · intro q _
    exact Finset.mem_range.mpr (by omega)
  · intro q hq q' hq' e
    simp only [Finset.mem_range] at hq hq'
    omega
  · intro q hq
    refine ⟨n-q, Finset.mem_range.mpr (by omega), Nat.sub_sub_self ?_⟩
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  · intro q hq
    have hqn := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
    rw [h q hqn, parity n k q hk hqn, hodd.neg_one_pow]
    simp

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Matrix Equiv
variable {n : ℕ}

private def exchange (i : Fin (2*n)) : Fin (2*n) :=
  if h : i.val < n then after ⟨i,h⟩ else before ⟨i.val-n,by omega⟩

private lemma exchange_l (i : Fin n) : exchange (before i) = after i := by
  simp [exchange,before]

private lemma exchange_r (i : Fin n) : exchange (after i) = before i := by
  simp [exchange,after]

private def exchangePerm (n : ℕ) : Perm (Fin (2*n)) where
  toFun := exchange
  invFun := exchange
  left_inv := by
    apply two_halves <;> intro i <;> simp [exchange_l, exchange_r]
  right_inv := by
    apply two_halves <;> intro i <;> simp [exchange_l, exchange_r]

private lemma exchange_side (i : Fin (2*n)) :
    n ≤ (exchangePerm n i).val ↔ i.val < n := by
  change n ≤ (exchange i).val ↔ _
  unfold exchange
  split <;> simp only [after,before] <;> omega

private lemma exchange_level (π : Perm (Fin (2*n))) :
    level n (π * exchangePerm n) = n - level n π := by
  have e : level n (π * exchangePerm n) = countCell π false false := by
    unfold level first countCell
    refine Finset.card_bij (fun i _ => exchangePerm n i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
      have hc := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [side] using (exchange_side i).mpr hc
      · simpa [side,Perm.mul_apply] using hb
    · exact fun _ _ _ _ h => (exchangePerm n).injective h
    · intro i hi
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
      have hc : n ≤ i.val := by simpa [side] using (Finset.mem_filter.mp ha).2
      refine ⟨(exchangePerm n).symm i, ?_, (exchangePerm n).apply_symm_apply i⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [← exchange_side, Equiv.apply_symm_apply]
        exact hc
      · simpa [side,Perm.mul_apply] using hb
  have hcol := cell_cols π false
  have hsize : (Finset.univ.filter (fun i => side (n:=n) i = false)).card = n := by
    refine Eq.trans ?_ (card_first n)
    refine Finset.card_bij (fun i _ => (exchangePerm n).symm i) ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← exchange_side, Equiv.apply_symm_apply]
      simpa [side] using (Finset.mem_filter.mp hi).2
    · exact fun _ _ _ _ h => (exchangePerm n).symm.injective h
    · intro i hi
      refine ⟨exchangePerm n i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (exchangePerm n).symm_apply_apply i⟩
      simpa [side] using (exchange_side i).mpr (Finset.mem_filter.mp hi).2
  rw [hsize, count_eq_level] at hcol
  omega

private lemma exchange_fock (m n : ℕ) (v : Fin m → ℕ) :
    permOp (exchangePerm n) * otimes (fockProj (n:=n) v) (fockProj (n:=n) v) =
      otimes (fockProj (n:=n) v) (fockProj (n:=n) v) := by
  ext i j
  have hl : fstHalf (i ∘ exchangePerm n) = sndHalf i :=
    funext fun a => congrArg i (exchange_l a)
  have hr : sndHalf (i ∘ exchangePerm n) = fstHalf i :=
    funext fun a => congrArg i (exchange_r a)
  rw [perm_entry]
  simp only [otimes, Matrix.of_apply, hl, hr, fockProj, Matrix.vecMulVec_apply]
  ring

theorem odd_trace (m n k : ℕ) (hk : k ≤ n) (ho : Odd k) (v : Fin m → ℕ)
    (hfix : E m n * otimes (fockProj (n:=n) v) (fockProj (n:=n) v) =
      otimes (fockProj (n:=n) v) (fockProj (n:=n) v)) :
    Matrix.trace (youngProj m n k * otimes (fockProj (n:=n) v) (fockProj (n:=n) v)) = 0 := by
  let R := otimes (fockProj (n:=n) v) (fockProj (n:=n) v)
  have hs (q : ℕ) (hq : q ≤ n) : bswap m n (n-q) * R = bswap m n q * R := by
    have he := exchange_level (canonical hq)
    rw [level_canonical] at he
    have h1 := project_perm m n (canonical hq * exchangePerm n)
    have h2 := project_perm m n (canonical hq)
    rw [he, rep] at h1
    rw [level_canonical] at h2
    rw [← h1, ← h2]
    dsimp only [R]
    simp only [Matrix.mul_assoc, hfix, exchange_fock]
  rw [identified m n k hk, pieces, Finset.sum_mul, Matrix.trace_sum]
  simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  exact odd_zero n k hk ho (fun q => Matrix.trace (bswap m n q * R))
    fun q hq => congrArg Matrix.trace (hs q hq)

end PhotonicLXEB.Young
namespace PhotonicLXEB.Young

private theorem row_power (n k s : ℕ) (hk : k ≤ n) (hs : s ≤ k) (z : ℂ) :
    (∑ q ∈ Finset.Icc s n,
        ((n.choose q : ℂ) * ((n-k).choose (q-s) : ℂ)) * (z^q / (n.choose q : ℂ))) =
      (1+z)^(n-k) * z^s := by
  calc
    _ = ∑ q ∈ Finset.Icc s n, ((n-k).choose (q-s) : ℂ) * z^q := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hpos : 0 < n.choose q := Nat.choose_pos (Finset.mem_Icc.mp hq).2
      have hne : (n.choose q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
    _ = ∑ q ∈ Finset.Icc s (n-k+s), ((n-k).choose (q-s) : ℂ) * z^q := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        simp only [Finset.mem_Icc] at hq ⊢
        omega
      · intro q hq hq'
        simp only [Finset.mem_Icc] at hq hq'
        rw [Nat.choose_eq_zero_of_lt (show n-k < q-s by omega), Nat.cast_zero, zero_mul]
    _ = _ := by
      symm
      rw [add_comm 1 z, add_pow, Finset.sum_mul]
      refine Finset.sum_bij (fun i _ => i+s) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
        omega
      · intro i _ j _ hij
        exact Nat.add_right_cancel hij
      · intro q hq
        simp only [Finset.mem_Icc] at hq
        exact ⟨q-s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        rw [Nat.add_sub_cancel, pow_add, one_pow]
        ring

theorem transform (n k : ℕ) (hk : k ≤ n) (z : ℂ) :
    (∑ q ∈ Finset.range (n+1), ((swapCoeff n k q : ℚ):ℂ) * (z^q / (n.choose q:ℂ))) =
      (1+z)^(n-k) * (lead n k * ∑ s ∈ Finset.range (k+1),
        ((k.choose s:ℂ) * (-z)^s) / ((2*n-k).choose (n-s):ℂ)) := by
  have h := join_coeff n k hk (fun q => z^q / (n.choose q : ℂ))
  simp only [smul_eq_mul] at h
  rw [h, mul_left_comm ((1+z)^(n-k)) (lead n k)]
  apply congrArg (fun v => lead n k * v)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [row_power n k s hk (Nat.le_of_lt_succ (Finset.mem_range.mp hs)) z,
    show -z = (-1:ℂ) * z by simp, mul_pow]
  ring

theorem at_minus_one (n k : ℕ) (hk : k ≤ n) :
    (lead n k * ∑ s ∈ Finset.range (k+1),
      ((k.choose s:ℂ) * (-(-1:ℂ))^s) / ((2*n-k).choose (n-s):ℂ)) ≠ 0 := by
  have hreal : 0 <
      (2*(n:ℝ) - 2*k + 1) / (2*(n:ℝ)-k+1) * (n.choose k : ℝ) *
        ∑ s ∈ Finset.range (k+1), (k.choose s : ℝ) / ((2*n-k).choose (n-s) : ℝ) := by
    have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
    have h1 : 0 < 2*(n:ℝ) - 2*k + 1 := by linarith
    have h2 : 0 < 2*(n:ℝ) - k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine mul_pos (mul_pos (div_pos h1 h2) (by exact_mod_cast Nat.choose_pos hk)) ?_
    refine Finset.sum_pos (fun s hs => ?_) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
    have hsk := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    exact div_pos (by exact_mod_cast Nat.choose_pos hsk)
      (by exact_mod_cast Nat.choose_pos (show n-s ≤ 2*n-k by omega))
  have hc := Complex.ofReal_ne_zero.mpr hreal.ne'
  push_cast at hc
  simpa only [lead, neg_neg, one_pow, mul_one] using hc

end PhotonicLXEB.Young
namespace PhotonicLXEB.Young
open Finset Matrix
noncomputable section

def C (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => ((swapCoeff n i.val j.val : ℚ) : ℂ)

def residual (n k : ℕ) (z : ℂ) : ℂ :=
  lead n k * ∑ s ∈ range (k+1), ((k.choose s:ℂ) * (-z)^s) / ((2*n-k).choose (n-s):ℂ)

lemma triangular (n : ℕ) (v : Fin (n+1) → ℂ) (h : v ᵥ* C n = 0) (z : ℂ) :
    (∑ i : Fin (n+1), v i * ((1+z)^(n-i.val) * residual n i.val z)) = 0 := by
  have formula (i : Fin (n+1)) :
      (1+z)^(n-i.val) * residual n i.val z =
        ∑ j : Fin (n+1), C n i j * (z^j.val / (n.choose j.val:ℂ)) := by
    have e := transform n i.val (Nat.le_of_lt_succ i.isLt) z
    rw [← Fin.sum_univ_eq_sum_range] at e
    exact e.symm
  simp_rw [formula,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro j _
  rw [← sum_mul]
  change (v ᵥ* C n) j * _ = 0
  rw [h, Pi.zero_apply, zero_mul]

theorem independent (n : ℕ) (v : Fin (n+1) → ℂ) (h : v ᵥ* C n = 0) :
    v = 0 := by
  classical
  by_contra hn
  let S := Finset.univ.filter (fun i => v i ≠ 0)
  obtain ⟨j,hj,hm⟩ := exists_max_image S Fin.val (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  let R (z : ℂ) := ∑ i ∈ S, v i * ((1+z)^(j.val-i.val) * residual n i.val z)
  have hcont : Continuous R := by unfold R residual; fun_prop
  have heq : R = fun _ => 0 := by
    apply Continuous.ext_on (dense_compl_singleton (-1:ℂ)) hcont continuous_const
    intro z hz
    have hne : 1+z ≠ 0 := by
      intro he
      exact hz (show z = -1 by linear_combination he)
    change R z = 0
    apply (mul_eq_zero.mp (show (1+z)^(n-j.val) * R z = 0 from ?_)).resolve_left (pow_ne_zero _ hne)
    unfold R
    rw [mul_sum,← triangular n v h z]
    refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ ?_
    · intro i hi
      have h0 : v i = 0 := by simpa [S] using (mem_sdiff.mp hi).2
      rw [h0,zero_mul]
    · intro i hi
      have hij := hm i hi
      rw [show n - i.val = n - j.val + (j.val-i.val) by omega, pow_add]
      ring
  have hjz := congrFun heq (-1)
  change (∑ i ∈ S, v i * ((1+(-1:ℂ))^(j.val-i.val) * residual n i.val (-1))) = 0 at hjz
  rw [sum_eq_single_of_mem j hj] at hjz
  · rw [Nat.sub_self,pow_zero,one_mul] at hjz
    exact mul_ne_zero (mem_filter.mp hj).2 (at_minus_one n j.val (Nat.le_of_lt_succ j.isLt)) hjz
  · intro i hi hnij
    have hlt : i.val < j.val := lt_of_le_of_ne (hm i hi) (fun e => hnij (Fin.ext e))
    rw [add_neg_cancel,zero_pow (by omega : j.val-i.val ≠ 0),zero_mul,mul_zero]

theorem C_unit (n : ℕ) : IsUnit (C n) := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro x y h
  apply sub_eq_zero.mp
  apply independent n
  rw [Matrix.sub_vecMul]
  exact sub_eq_zero.mpr h

end
end PhotonicLXEB.Young
namespace PhotonicLXEB.Young
open Matrix
open scoped ComplexOrder

theorem p_mul (m n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    youngProj m n i * youngProj m n j = if i = j then youngProj m n i else 0 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [lin_prod]
  have hx : (youngProj m n j).toEuclideanLin x ∈ symSym m n ⊓ isotypic m (2*n) j := by
    rw [identified m n j hj]
    exact pieces_range m n j hj ⟨x,rfl⟩
  let U := symSym m n ⊓ isotypic m (2*n) i
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    nth_rw 1 [youngProj]
    rw [LinearEquiv.apply_symm_apply]
    exact U.starProjection_eq_self_iff.mpr hx
  · rw [if_neg h, map_zero, LinearMap.zero_apply]
    nth_rw 1 [youngProj]
    rw [LinearEquiv.apply_symm_apply]
    apply U.starProjection_apply_eq_zero_iff.mpr
    intro y hy
    exact orthogonal_iso (fun k hk v hv => iso_eigen (by omega) v hv) hi hj h hy.2 hx.2

theorem p_hermitian (m n i : ℕ) : (youngProj m n i).IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rw [youngProj, LinearEquiv.apply_symm_apply]
  intro x y
  let U := symSym m n ⊓ isotypic m (2*n) i
  change inner ℂ (U.starProjection x) y = inner ℂ x (U.starProjection y)
  exact U.inner_starProjection_left_eq_right x y

theorem p_trace_zero (m n i : ℕ) (hi : i ≤ n) (h : (youngProj m n i).trace = 0) :
    youngProj m n i = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [(p_hermitian m n i).eq, p_mul m n i i hi hi, if_pos rfl, h]

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Matrix Finset
noncomputable section
theorem span_swap (m n : ℕ) (q : Fin (n+1)) :
    bswap m n q.val ∈ Submodule.span ℂ (Set.range (fun k : Fin (n+1) => youngProj m n k.val)) := by
  have expan (k : Fin (n+1)) : youngProj m n k.val =
      ∑ j : Fin (n+1), C n k j • bswap m n j.val := by
    rw [identified m n _ (Nat.le_of_lt_succ k.isLt),pieces,← Fin.sum_univ_eq_sum_range]
    rfl
  have inv : (∑ k : Fin (n+1), (C n)⁻¹ q k • youngProj m n k.val) = bswap m n q.val := by
    simp_rw [expan,Finset.smul_sum,smul_smul]
    rw [sum_comm]
    simp_rw [← Finset.sum_smul,← Matrix.mul_apply, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (C_unit n))]
    simp [Matrix.one_apply,ite_smul]
  rw [← inv]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩))

theorem span_corners (m n : ℕ) (T : Op m (2*n))
    (hT : T ∈ Submodule.span ℂ (Set.range (fun π : Equiv.Perm (Fin (2*n)) => permOp (m:=m) π))) :
    E m n * T * E m n ∈ Submodule.span ℂ (Set.range (fun k : Fin (n+1) => youngProj m n k.val)) := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨π,rfl⟩ := hx
    rw [project_perm]
    exact span_swap m n ⟨level n π,Nat.lt_succ_of_le (level_le π)⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm,smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem trace_pair (m n : ℕ) (F T : Op m (2*n))
    (hT : T ∈ Submodule.span ℂ (Set.range (fun k : Fin (n+1) => youngProj m n k.val))) :
    (T * F).trace = ∑ i : Fin (n+1),
      (youngProj m n i.val * T).trace / (youngProj m n i.val).trace *
      (youngProj m n i.val * F).trace := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    have hj := Nat.le_of_lt_succ j.isLt
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [p_mul _ _ _ _ hj hj,if_pos rfl]
      by_cases h : (youngProj m n j.val).trace = 0
      · simp [p_trace_zero _ _ _ hj h]
      rw [div_self h,one_mul]
    · intro i _ hij
      rw [p_mul _ _ _ _ (Nat.le_of_lt_succ i.isLt) hj,if_neg (fun e => hij (Fin.ext e))]
      simp
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [add_mul,mul_add,Matrix.trace_add,hx,hy,add_div,sum_add_distrib]
  | smul a x _ hx =>
    simp only [smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,hx,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring

end
end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Matrix
theorem compressed_span (m n : ℕ) (T : Op m (2*n))
    (hT : ∀ U : Matrix.unitaryGroup (Fin m) ℂ,
      tensorPow U.val (2*n) * T = T * tensorPow U.val (2*n))
    (hE : E m n * T * E m n = T) :
    T ∈ Submodule.span ℂ (Set.range (fun k : Fin (n+1) => youngProj m n k.val)) := by
  have H := HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span T hT
  have perm (π : Equiv.Perm (Fin (2*n))) :
      IncoherentPurity.Adaptive.permutationOp m (2*n) π = permOp (m:=m) π := by
    classical
    ext i j
    have iff : i = j ∘ π.symm ↔ j = i ∘ π := by
      constructor
      · rintro rfl
        funext x
        simp
      · rintro rfl
        funext x
        simp
    simp only [IncoherentPurity.Adaptive.permutationOp,permOp, Matrix.of_apply,iff]
  rw [← hE]
  apply span_corners
  convert H using 4
  exact (perm _).symm

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

theorem sum_evens (n : ℕ) (f : ℕ → ℂ) (h : ∀ i ≤ n, Odd i → f i = 0) :
    (∑ i : Fin (n+1), f i.val) = ∑ r ∈ Finset.range (n/2+1), f (2*r) := by
  rw [Fin.sum_univ_eq_sum_range]
  symm
  calc
    _ = ∑ i ∈ (Finset.range (n+1)).filter (fun i => i % 2 = 0), f i := by
      refine Finset.sum_bij (fun r _ => 2*r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢
        omega
      · intro r _ s _ e
        omega
      · intro i hi
        simp only [Finset.mem_range, Finset.mem_filter] at hi
        exact ⟨i/2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    _ = _ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hout
      simp only [Finset.mem_filter, Finset.mem_range] at hi hout
      exact h i (by omega) ⟨i/2, by omega⟩

end PhotonicLXEB.Young
namespace PhotonicLXEB.Young
open Matrix
/-- In each tensor coordinate the Gram matrix is the identity. -/
lemma tensor_gram {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (tensorPow (U : Matrix (Fin m) (Fin m) ℂ) n)ᴴ *
      tensorPow (U : Matrix (Fin m) (Fin m) ℂ) n = 1 := by
  classical
  let A : Matrix (Fin m) (Fin m) ℂ := U
  have hU : Aᴴ * A = 1 := U.property.1
  ext i j
  let g (a : Fin n) (k : Fin m) := star (A k (i a)) * A k (j a)
  have hcol (a : Fin n) : ∑ k, g a k = if i a = j a then (1 : ℂ) else 0 := by
    change (Aᴴ * A) (i a) (j a) = _
    rw [hU, Matrix.one_apply]
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, tensorPow, Matrix.of_apply, star_prod,
    ← Finset.prod_mul_distrib]
  change (∑ k : Tup m n, ∏ a, g a (k a)) = _
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin m) g]
  by_cases hij : i = j
  · subst j
    simp [hcol]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hij
    rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hcol, if_neg ha])

lemma perm_tensor_comm {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (π : Equiv.Perm (Fin n)) :
    permOp π * tensorPow A n = tensorPow A n * permOp π := by
  classical
  ext i j
  have hs (k : Tup m n) : j = k ∘ π ↔ k = j ∘ π.symm := by
    constructor
    · intro hk
      rw [hk]
      funext a
      simp
    · intro hk
      rw [hk]
      funext a
      simp
  simp only [Matrix.mul_apply, permOp, Matrix.of_apply, hs, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [tensorPow, Matrix.of_apply, Function.comp_apply]
  exact Fintype.prod_equiv π (fun a => A (i (π a)) (j a))
    (fun a => A (i a) (j (π.symm a))) (by intro a; simp)

lemma sym_tensor_comm {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    symProj m n * tensorPow A n = tensorPow A n * symProj m n := by
  unfold symProj
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  simp_rw [perm_tensor_comm]

lemma E_comm {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) :
    E m n * tensorPow U (2*n) = tensorPow U (2*n) * E m n := by
  rw [expand_tensor,smul_mul_assoc,mul_smul_comm]
  simp only [Finset.sum_mul, Finset.mul_sum, perm_tensor_comm]

lemma P_comm {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (k : ℕ) (hk : k ≤ n) :
    youngProj m n k * tensorPow U (2*n) = tensorPow U (2*n) * youngProj m n k := by
  rw [identified _ _ _ hk, pieces,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [smul_mul_assoc,mul_smul_comm]
  have h := project_perm m n (canonical (Nat.le_of_lt_succ (Finset.mem_range.mp hq)))
  rw [level_canonical] at h
  rw [← h,Matrix.mul_assoc, E_comm, ← Matrix.mul_assoc,Matrix.mul_assoc (E m n),
    perm_tensor_comm,← Matrix.mul_assoc,E_comm]
  simp only [Matrix.mul_assoc]

lemma fock_fix {m n : ℕ} (v : Fin m → ℕ) :
    E m n * otimes (fockProj (n:=n) v) (fockProj (n:=n) v) =
      otimes (fockProj (n:=n) v) (fockProj (n:=n) v) := by
  have h (π : Equiv.Perm (Fin n)) : permOp π * fockProj v = fockProj (n:=n) v := by
    ext i j
    have ho : occ (i ∘ π) = occ i := by
      funext a
      unfold occ
      refine Finset.card_bij (fun k _ => π k) ?_ (fun _ _ _ _ h => π.injective h) ?_
      · simp
      · intro b hb
        exact ⟨π.symm b,by simpa using hb,π.apply_symm_apply _⟩
    simp only [Matrix.mul_apply,permOp,Matrix.of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp only [fockProj, Matrix.vecMulVec_apply, fockVec,ho]
  have hs : symProj m n * fockProj v = fockProj v := by
    rw [symProj,smul_mul_assoc,Finset.sum_mul]
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    exact inv_smul_smul₀ (by exact_mod_cast (Nat.factorial_ne_zero n)) _
  rw [E,TensorCoord.mul_otimes,hs]
end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

theorem projected_moment {m n : ℕ} (ρ : Op m n) (v : Fin m → ℕ) (T : Op m (2*n))
    (hT : ∀ U : Matrix.unitaryGroup (Fin m) ℂ,
      tensorPow U.val (2*n) * T = T * tensorPow U.val (2*n))
    (hE : E m n * T * E m n = T)
    (hp : ∀ k ≤ n, (youngProj m n k * T).trace =
      (youngProj m n k * otimes ρ ρ).trace) :
    (T * otimes (fockProj (n:=n) v) (fockProj (n:=n) v)).trace =
      ∑ r ∈ Finset.range (n / 2 + 1),
        (youngProj m n (2 * r) * otimes ρ ρ).trace / (youngProj m n (2 * r)).trace *
          (youngProj m n (2 * r) * otimes (fockProj (n := n) v) (fockProj (n := n) v)).trace := by
  let F := otimes (fockProj (n:=n) v) (fockProj (n:=n) v)
  let f (k : ℕ) := (youngProj m n k * otimes ρ ρ).trace / (youngProj m n k).trace *
    (youngProj m n k * F).trace
  rw [trace_pair m n F T (compressed_span m n T hT hE)]
  refine Eq.trans ?_ (sum_evens n f ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [hp _ (Nat.le_of_lt_succ i.isLt)]
  · intro i hi ho
    unfold f F
    rw [odd_trace m n i hi ho v (fock_fix v),mul_zero]
end PhotonicLXEB.Young
namespace PhotonicLXEB.Young
open Matrix
open scoped ComplexOrder
variable {m n : ℕ}

noncomputable def orbit2 (ρ : Op m n) (U : Matrix.unitaryGroup (Fin m) ℂ) : Op m (2*n) :=
  tensorPow U.val (2*n) * otimes ρ ρ * (tensorPow U.val (2*n))ᴴ

lemma orbit2_trace (ρ : Op m n) (U : Matrix.unitaryGroup (Fin m) ℂ) (k : ℕ) (hk : k ≤ n) :
    (youngProj m n k * orbit2 ρ U).trace = (youngProj m n k * otimes ρ ρ).trace := by
  rw [orbit2,← Matrix.mul_assoc,← Matrix.mul_assoc,P_comm _ _ hk,
    Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,tensor_gram U,one_mul]

lemma orbit2_fix (ρ : Op m n) (hρ : IsSymState ρ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    E m n * orbit2 ρ U * E m n = orbit2 ρ U := by
  have h1 : E m n * otimes ρ ρ = otimes ρ ρ := by
    rw [E,TensorCoord.mul_otimes,hρ.2]
  have h2 : otimes ρ ρ * E m n = otimes ρ ρ := by
    have hs := congrArg Matrix.conjTranspose hρ.2
    rw [Matrix.conjTranspose_mul,hρ.1.1.isHermitian.eq,sym_herm] at hs
    rw [E,TensorCoord.mul_otimes,hs]
  have h3 : (tensorPow U.val (2*n))ᴴ * E m n = E m n * (tensorPow U.val (2*n))ᴴ := by
    have hs := congrArg Matrix.conjTranspose (E_comm (n:=n) U.val)
    simpa only [Matrix.conjTranspose_mul,E,tensor_herm] using hs
  rw [orbit2,← Matrix.mul_assoc,← Matrix.mul_assoc, E_comm, Matrix.mul_assoc _ (E m n) (otimes ρ ρ),h1,
    Matrix.mul_assoc,h3,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (E m n),h2]

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Matrix
open scoped ComplexOrder

lemma tensor_double {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    tensorPow U (2*n) = otimes (tensorPow U n) (tensorPow U n) := by
  apply Matrix.ext
  intro i j
  let e := finCongr (two_mul n).symm
  let f (a : Fin (n+n)) := U (i (e a)) (j (e a))
  calc
    _ = ∏ a, f a :=
      (Fintype.prod_equiv e f (fun a => U (i a) (j a)) fun _ => rfl).symm
    _ = _ := by
      rw [Fin.prod_univ_add]
      rfl

lemma adjoint_otimes {m n : ℕ} (X Y : Op m n) :
    (otimes X Y)ᴴ = otimes Xᴴ Yᴴ := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, otimes, Matrix.of_apply, star_mul, mul_comm]

lemma trace_otimes {m n : ℕ} (X Y : Op m n) :
    (otimes X Y).trace = X.trace * Y.trace := by
  calc
    _ = ∑ k : Tup m n × Tup m n, X k.1 k.1 * Y k.2 k.2 := by
      rw [Matrix.trace]
      exact Fintype.sum_equiv (TensorCoord.splitCopies m n) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul]
      simp only [Matrix.diag_apply, Finset.mul_sum]

lemma born_trace {m n : ℕ} (ρ : Op m n) (hρ : IsSymState ρ) (v : Fin m → ℕ)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    (outProb ρ U v : ℂ) =
      (tensorPow U n * ρ * (tensorPow U n)ᴴ * fockProj v).trace := by
  let X := tensorPow U n * ρ * (tensorPow U n)ᴴ
  let F := fockProj (n:=n) v
  have hX : Xᴴ = X := by
    unfold X
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.1.1.isHermitian.eq, ← Matrix.mul_assoc]
  have hF : Fᴴ = F := by
    apply Matrix.ext
    intro i j
    simp [F, fockProj, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  have h : star (X * F).trace = (X * F).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX, hF, Matrix.trace_mul_comm]
  change (((X * F).trace.re : ℝ) : ℂ) = _
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · change 0 = (X * F).trace.im
    linarith

lemma pointwise {m n : ℕ} (ρ : Op m n) (hρ : IsSymState ρ) (v : Fin m → ℕ)
    (U : Matrix.unitaryGroup (Fin m) ℂ) :
    ((outProb ρ U.val v ^ 2 : ℝ) : ℂ) =
      (orbit2 ρ U * otimes (fockProj (n:=n) v) (fockProj (n:=n) v)).trace := by
  rw [Complex.ofReal_pow, born_trace ρ hρ, sq, orbit2, tensor_double, adjoint_otimes,
    TensorCoord.mul_otimes, TensorCoord.mul_otimes, TensorCoord.mul_otimes, trace_otimes]

end PhotonicLXEB.Young


namespace PhotonicLXEB.Young
open MeasureTheory Matrix QAdvFew.PoQOracle.Supplement
open scoped Matrix.Norms.Elementwise
variable {m n : ℕ}

lemma tensor_product (A B : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) :
    tensorPow (A * B) n = tensorPow A n * tensorPow B n := by
  classical
  ext i j
  simp only [tensorPow, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ : Fin n => Fin m)
    (fun a k => A (i a) k * B k (j a))

lemma tensor_cont (m n : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ => tensorPow U.val n) := by
  apply continuous_matrix
  intro i j
  simp only [tensorPow, Matrix.of_apply]
  apply continuous_finsetProd
  intro a _
  exact (continuous_apply (j a)).comp ((continuous_apply (i a)).comp continuous_subtype_val)

lemma orbit2_cont (ρ : Op m n) : Continuous (orbit2 ρ) := by
  have ht := tensor_cont m (2*n)
  exact (ht.matrix_mul continuous_const).matrix_mul ht.star

lemma compact_integrable {F : Type} [NormedAddCommGroup F]
    (f : Matrix.unitaryGroup (Fin m) ℂ → F) (hf : Continuous f) :
    Integrable f (haarU (Fin m)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Left translation of Haar measure acts by conjugation on the orbit. -/
lemma orbit2_translate (ρ : Op m n) (V U : Matrix.unitaryGroup (Fin m) ℂ) :
    tensorPow V.val (2*n) * orbit2 ρ U * (tensorPow V.val (2*n))ᴴ =
      orbit2 ρ (V * U) := by
  have h : (V * U).val = V.val * U.val := rfl
  simp only [orbit2, h, tensor_product, Matrix.conjTranspose_mul, Matrix.mul_assoc]

noncomputable def mean2 (ρ : Op m n) : Op m (2*n) :=
  ∫ U, orbit2 ρ U ∂haarU (Fin m)

lemma commute_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [CompleteSpace F] (ρ : Op m n) (L : Op m (2*n) →ₗ[ℂ] F) :
    L (mean2 ρ) = ∫ U, L (orbit2 ρ U) ∂haarU (Fin m) :=
  ((LinearMap.toContinuousLinearMap L).integral_comp_comm (compact_integrable _ (orbit2_cont ρ))).symm

lemma mean2_comm (ρ : Op m n) (V : Matrix.unitaryGroup (Fin m) ℂ) :
    tensorPow V.val (2*n) * mean2 ρ = mean2 ρ * tensorPow V.val (2*n) := by
  let B := tensorPow V.val (2*n)
  have : (haarU (Fin m)).IsMulLeftInvariant := by unfold haarU; infer_instance
  have hf : B * mean2 ρ * Bᴴ = mean2 ρ := by
    calc
      _ = ∫ U, B * orbit2 ρ U * Bᴴ ∂haarU (Fin m) :=
        commute_integral ρ ((LinearMap.mulRight ℂ Bᴴ).comp (LinearMap.mulLeft ℂ B))
      _ = ∫ U, orbit2 ρ (V * U) ∂haarU (Fin m) := by
        exact integral_congr_ae (Filter.Eventually.of_forall (orbit2_translate ρ V))
      _ = mean2 ρ := integral_mul_left_eq_self (μ := haarU (Fin m)) (orbit2 ρ) V
  have h := congrArg (fun M => M * B) hf
  change B * mean2 ρ = mean2 ρ * B
  have he : Bᴴ * B = 1 := tensor_gram V
  simpa only [Matrix.mul_assoc, he, mul_one] using h

lemma mean2_fix (ρ : Op m n) (hρ : IsSymState ρ) :
    E m n * mean2 ρ * E m n = mean2 ρ := by
  calc
    _ = ∫ U, E m n * orbit2 ρ U * E m n ∂haarU (Fin m) :=
      commute_integral ρ ((LinearMap.mulRight ℂ (E m n)).comp (LinearMap.mulLeft ℂ (E m n)))
    _ = mean2 ρ := integral_congr_ae (Filter.Eventually.of_forall (orbit2_fix ρ hρ))

lemma mean2_trace (ρ : Op m n) (k : ℕ) (hk : k ≤ n) :
    (youngProj m n k * mean2 ρ).trace = (youngProj m n k * otimes ρ ρ).trace := by
  calc
    _ = ∫ U, (youngProj m n k * orbit2 ρ U).trace ∂haarU (Fin m) :=
      commute_integral ρ ((Matrix.traceLinearMap (Tup m (2*n)) ℂ ℂ).comp
        (LinearMap.mulLeft ℂ (youngProj m n k)))
    _ = ∫ _U : Matrix.unitaryGroup (Fin m) ℂ,
          (youngProj m n k * otimes ρ ρ).trace ∂haarU (Fin m) :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => orbit2_trace ρ U k hk)
    _ = _ := by simp

end PhotonicLXEB.Young

open PhotonicLXEB PhotonicLXEB.Young MeasureTheory Matrix QAdvFew.PoQOracle.Supplement
open scoped Matrix.Norms.Elementwise

theorem solution (m n : ℕ) (hm : 1 ≤ m) (ρ : Op m n) (hρ : IsSymState ρ)
    (v : Fin m → ℕ) (hv : v ∈ occPatterns m n) :
    ((∫ U, (outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v) ^ 2
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin m) : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        (youngProj m n (2 * r) * otimes ρ ρ).trace / (youngProj m n (2 * r)).trace *
          (youngProj m n (2 * r) * otimes (fockProj (n := n) v) (fockProj (n := n) v)).trace := by
  let F := otimes (fockProj (n:=n) v) (fockProj (n:=n) v)
  refine Eq.trans ?_ (projected_moment ρ v (mean2 ρ)
    (mean2_comm ρ) (mean2_fix ρ hρ) (mean2_trace ρ))
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ U, (orbit2 ρ U * F).trace ∂haarU (Fin m) :=
      integral_congr_ae (Filter.Eventually.of_forall (pointwise ρ hρ v))
    _ = (mean2 ρ * F).trace :=
      (commute_integral ρ ((Matrix.traceLinearMap (Tup m (2*n)) ℂ ℂ).comp
        (LinearMap.mulRight ℂ F))).symm
