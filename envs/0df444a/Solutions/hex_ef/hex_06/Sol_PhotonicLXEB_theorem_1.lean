-- Prove2me | solution 1 for PhotonicLXEB.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T22:48:37.776535+00:00
-- url     : https://prove2.me/submissions/a1be4655-2e00-4804-8d4a-357447c92b16

import Definitions.hex_73.hex_0c.Def_PhotonicLXEB_IsAvgAnticonc
import Definitions.hex_92.hex_ce.Def_PhotonicLXEB_AC
import Definitions.hex_33.hex_04.Def_PhotonicLXEB_acClosedBS
import Mathlib
import Definitions.hex_ed.hex_58.Def_PhotonicLXEB_youngProj
import Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Definitions.hex_04.hex_24.Def_PhotonicLXEB_swapCoeff
import Definitions.hex_fe.hex_05.Def_PhotonicLXEB_outProb
import Definitions.hex_ce.hex_0c.Def_PhotonicLXEB_bswap
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_68.hex_da.Def_PhotonicLXEB_Dmn
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch

/- Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
   Proposition 3. Formal statement by Iris Ye. Alexander Richard Towell,
   Shannon (OpenAI Codex, GPT-6) and Codex subagents.
   Replaying our proofs of Proposition 1, Lemma 2 and Proposition 10,
   with common declarations shared. The commutant theorem is by
   stockfish-soup (e792bb42-ad26-4f84-a6b3-b056ba0fc2e4). -/
section TwirlReplay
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

theorem p1_standalone (m n : ℕ) (hm : 1 ≤ m) (ρ : Op m n) (hρ : IsSymState ρ)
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

end TwirlReplay

section AverageReplay
open Matrix


/- Kolarovszki, Kaposi, Zimborás and Oszmaniec, arXiv:2604.15258v2,
Proposition 9, Eq. (B4). Statement by Iris Ye. Proof by Shannon (OpenAI Codex, GPT-6) and Codex
subagents under Alexander Richard Towell's direction. Incorporates the
Euler relation from our Proposition 8 and fiber counts from our Lemma 3.
The supporting arguments are proved here in full. -/

noncomputable section
namespace PhotonicLXEB
namespace Resolve

variable {m n : ℕ}

abbrev Fiber (i : Fin n → Fin m) (k : Fin m) := {a : Fin n // i a = k}

def splitFiber (i j : Fin n → Fin m) (p : {σ : Equiv.Perm (Fin n) // i = j ∘ σ})
    (k : Fin m) : Fiber i k ≃ Fiber j k where
  toFun x := ⟨p.1 x.1, (congrFun p.2 x.1).symm.trans x.2⟩
  invFun x := ⟨p.1.symm x.1, by rw [congrFun p.2 (p.1.symm x.1)]; simp [x.2]⟩
  left_inv x := by apply Subtype.ext; exact p.1.symm_apply_apply x.1
  right_inv x := by apply Subtype.ext; exact p.1.apply_symm_apply x.1

def fuseFiber (i j : Fin n → Fin m) (p : ∀ k, Fiber i k ≃ Fiber j k) :
    {σ : Equiv.Perm (Fin n) // i = j ∘ σ} :=
  ⟨((Equiv.sigmaFiberEquiv i).symm.trans (Equiv.sigmaCongrRight p)).trans
     (Equiv.sigmaFiberEquiv j), by
    funext a
    exact (p (i a) ⟨a,rfl⟩).2.symm⟩

/-- Permutations matching two mode tuples are precisely families of bijections of their fibers. -/
def matching (i j : Fin n → Fin m) :
    {σ : Equiv.Perm (Fin n) // i = j ∘ σ} ≃ (∀ k, Fiber i k ≃ Fiber j k) where
  toFun := splitFiber i j
  invFun := fuseFiber i j
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv p := by
    funext k
    apply Equiv.ext
    rintro ⟨a,ha⟩
    subst k
    apply Subtype.ext
    rfl

lemma eqv_card (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = Nat.factorial (Fintype.card α) := by
  let e := Fintype.equivOfCardEq h
  let q : (α ≃ β) ≃ Equiv.Perm α := Equiv.equivCongr (Equiv.refl α) e.symm
  rw [Fintype.card_congr q, Fintype.card_perm]


lemma occ_fiber (i : Tup m n) (k : Fin m) :
    Fintype.card (Fiber i k) = occ i k :=
  Fintype.card_subtype (fun a => i a = k)

lemma match_count (i j : Tup m n) :
    Fintype.card {σ : Equiv.Perm (Fin n) // i = j ∘ σ} =
    if occ i = occ j then ∏ k, Nat.factorial (occ i k) else 0 := by
  split
  next h =>
    rw [Fintype.card_congr (matching i j), Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro k _
    have eq : Fintype.card (Fiber i k) = Fintype.card (Fiber j k) := by
      rw [occ_fiber, occ_fiber,h]
    rw [eqv_card _ _ eq,occ_fiber]
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun σ => h ?_⟩
    funext k
    rw [← occ_fiber, ← occ_fiber]
    exact Fintype.card_congr (splitFiber i j σ k)

lemma sym_entry (j i : Tup m n) :
    symProj m n j i =
      if occ i = occ j then (∏ k, (Nat.factorial (occ j k) : ℂ)) / (Nat.factorial n : ℂ)
      else 0 := by
  rw [symProj, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp only [permOp, Matrix.of_apply]
  rw [Finset.sum_boole, ← Fintype.card_subtype, match_count]
  split
  next h => rw [h, Nat.cast_prod, div_eq_mul_inv, mul_comm]
  next => simp

lemma occ_mem (i : Tup m n) : occ i ∈ occPatterns m n := by
  apply Finset.Nat.mem_antidiagonalTuple.mpr
  simpa [occ] using Finset.sum_fiberwise Finset.univ i (fun _ => (1:ℕ))

lemma fock_entry (j i : Tup m n) :
    fockProj (occ j) j i =
      if occ i = occ j then (∏ k, (Nat.factorial (occ j k) : ℂ)) / (Nat.factorial n : ℂ)
      else 0 := by
  change fockVec (occ j) j * star (fockVec (occ j) i) = _
  unfold fockVec
  rw [if_pos rfl]
  split
  next h =>
    let q := (∏ k, (Nat.factorial (occ j k):ℝ)) / (Nat.factorial n:ℝ)
    have hq : 0 ≤ q := by unfold q; positivity
    change (Real.sqrt q : ℂ) * star (Real.sqrt q : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hq]
    simp [q]
  next => simp

end Resolve

theorem fock_complete (m n : ℕ) :
    (∑ v ∈ occPatterns m n, fockProj (n:=n) v) = symProj m n := by
  ext j i
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (occ j) (Resolve.occ_mem j)]
  · exact (Resolve.fock_entry j i).trans (Resolve.sym_entry j i).symm
  · intro v _ hv
    change fockVec v j * _ = 0
    simp [fockVec, Ne.symm hv]

end PhotonicLXEB
end

noncomputable section
namespace PhotonicLXEB.Multi

variable {m n q : ℕ}

lemma attain (v : Fin m → ℕ) (hv : v ∈ occPatterns m n) :
    ∃ i : Tup m n, occ i = v := by
  have hc : Fintype.card (Fin n) = Fintype.card (Σ j : Fin m, Fin (v j)) := by
    rw [Fintype.card_sigma]
    simpa using (Finset.Nat.mem_antidiagonalTuple.mp hv).symm
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun a => (e a).1, ?_⟩
  funext j
  have h : (∑ a : Fin n, if (e a).1 = j then (1 : ℕ) else 0) = v j := by
    rw [e.sum_comp (fun x => if x.1 = j then (1 : ℕ) else 0), Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro k _ hkj; simp [hkj]
  simpa only [occ, Finset.sum_boole, Nat.cast_id] using h

theorem count (v : Fin m → ℕ) (hv : v ∈ occPatterns m n) :
    ((Finset.univ.filter fun i : Tup m n => occ i = v).card : ℝ) *
      (∏ j, ((v j).factorial : ℝ)) = (n.factorial : ℝ) := by
  obtain ⟨j,hj⟩ := attain v hv
  have he : (∑ i : Tup m n, if occ i = v then ∏ k, (v k).factorial else 0) =
      n.factorial := by
    calc
      _ = ∑ i : Tup m n, ∑ σ : Equiv.Perm (Fin n), if i = j ∘ σ then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype, Resolve.match_count, hj]
        split
        · next h => rw [h]
        · rfl
      _ = _ := by rw [Finset.sum_comm]; simp [Fintype.card_perm]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at he
  exact_mod_cast he

def blocks (hq : q ≤ n) : Fin q ⊕ Fin (n-q) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hq))

def pieces (m : ℕ) (hq : q ≤ n) : Tup m n ≃ Tup m q × Tup m (n-q) :=
  (Equiv.arrowCongr (blocks hq).symm (Equiv.refl (Fin m))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

lemma first (hq : q ≤ n) (i : Tup m n) :
    (pieces m hq i).1 = i ∘ Fin.castLE hq := by
  funext j
  rfl

lemma total (hq : q ≤ n) (i : Tup m n) :
    occ i = occ (pieces m hq i).1 + occ (pieces m hq i).2 := by
  funext j
  have h := (blocks hq).sum_comp (fun k => if i k = j then (1 : ℕ) else 0)
  rw [Fintype.sum_sum_type] at h
  simp only [Finset.sum_boole, Nat.cast_id] at h
  exact h.symm

theorem prefix_count (hq : q ≤ n) (a b : Fin m → ℕ)
    (ha : a ∈ occPatterns m q) (hb : b ∈ occPatterns m (n-q)) :
    ((Finset.univ.filter fun i : Tup m n => occ i = a+b ∧ occ (i ∘ Fin.castLE hq) = a).card : ℝ) *
      (∏ j, ((a j).factorial : ℝ)) * (∏ j, ((b j).factorial : ℝ)) =
        (q.factorial : ℝ) * ((n-q).factorial : ℝ) := by
  have hc : (∑ i : Tup m n, if occ i = a+b ∧ occ (i ∘ Fin.castLE hq) = a then (1:ℝ) else 0) =
      (∑ u : Tup m q, if occ u = a then (1:ℝ) else 0) *
        (∑ v : Tup m (n-q), if occ v = b then (1:ℝ) else 0) := by
    calc
      _ = ∑ i : Tup m n, (if occ (pieces m hq i).1 = a then (1:ℝ) else 0) *
          (if occ (pieces m hq i).2 = b then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [total hq i, ← first hq i]
        by_cases h : occ (pieces m hq i).1 = a <;> simp [h]
      _ = _ := by
        rw [(pieces m hq).sum_comp (fun p =>
          (if occ p.1 = a then (1:ℝ) else 0) * (if occ p.2 = b then (1:ℝ) else 0)),
          Fintype.sum_prod_type, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
  simp only [Finset.sum_boole] at hc
  rw [hc, ← count a ha, ← count b hb]
  ring

end PhotonicLXEB.Multi
end

noncomputable section
namespace PhotonicLXEB.Multi

variable {m n q : ℕ}

def blockCount (hq : q ≤ n) (a b : Fin m → ℕ) : ℝ :=
  ((Finset.univ.filter fun i : Tup m n => occ i = a+b ∧ occ (i ∘ Fin.castLE hq) = a).card : ℝ)

lemma pair_expand (hq : q ≤ n) (v : Fin m → ℕ) (x : Tup m n × Tup m n) :
    (if occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq)
     then (1:ℝ) else 0) =
    ∑ a ∈ occPatterns m q, ∑ b ∈ occPatterns m (n-q),
      if a+b = v then
        (if occ x.1 = a+b ∧ occ (x.1 ∘ Fin.castLE hq) = a then (1:ℝ) else 0) *
        (if occ x.2 = a+b ∧ occ (x.2 ∘ Fin.castLE hq) = a then (1:ℝ) else 0) else 0 := by
  let a := occ (x.1 ∘ Fin.castLE hq)
  let b := occ (pieces m hq x.1).2
  have ht : occ x.1 = a + b := by rw [total hq x.1, first hq]
  have ha : a ∈ occPatterns m q := Resolve.occ_mem _
  have hb : b ∈ occPatterns m (n-q) := Resolve.occ_mem _
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [Finset.sum_eq_single_of_mem b hb]
    · rw [← ht]
      by_cases h : occ x.1 = v
      · simp [a, h, eq_comm]
      · simp [h]
    · intro j _ hj
      have ne : occ x.1 ≠ a + j := by rw [ht]; simpa using Ne.symm hj
      simp [ne]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    have ne : occ (x.1 ∘ Fin.castLE hq) ≠ j := Ne.symm hj
    simp [ne]

lemma pair_count (hq : q ≤ n) (v : Fin m → ℕ) :
    (((Finset.univ : Finset (Tup m n × Tup m n)).filter (fun x =>
      occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq))).card : ℝ) =
    ∑ a ∈ occPatterns m q, ∑ b ∈ occPatterns m (n-q),
      if a+b = v then (blockCount hq a b)^2 else 0 := by
  rw [← Finset.sum_boole]
  simp_rw [pair_expand hq v]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a+b = v
  · simp only [if_pos h, Fintype.sum_prod_type, blockCount, sq]
    rw [← Finset.sum_boole, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  · simp [h]

lemma choose_scale (k t : ℕ) (h : t ≤ k) :
    (k.choose t : ℝ) * (t.factorial : ℝ) * ((k-t).factorial : ℝ) = (k.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

lemma normalize (hq : q ≤ n) (a b : Fin m → ℕ)
    (ha : a ∈ occPatterns m q) (hb : b ∈ occPatterns m (n-q)) :
    ((((∏ i, ((a+b) i).factorial : ℕ) : ℝ) / (n.factorial : ℝ)) ^ 2) *
      (blockCount hq a b)^2 =
        (∏ i, ((Nat.choose (a i+b i) (a i) : ℝ)^2)) / (Nat.choose n q : ℝ)^2 := by
  let A := ∏ i, ((a i).factorial : ℝ)
  let B := ∏ i, ((b i).factorial : ℝ)
  let C := ∏ i, ((a i + b i).choose (a i) : ℝ)
  let F := ((∏ i, ((a+b) i).factorial : ℕ) : ℝ)
  have hab : C*A*B = F := by
    unfold C A B F
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa [Pi.add_apply] using choose_scale (a i+b i) (a i) (by omega)
  have hN : blockCount hq a b * A * B = (q.factorial : ℝ) * ((n-q).factorial : ℝ) :=
    prefix_count hq a b ha hb
  have hq' : (Nat.choose n q : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : A*B ≠ 0 := by dsimp [A,B]; positivity
  have he : (F / (n.factorial : ℝ)) * blockCount hq a b = C / (n.choose q : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hf hq']
    apply mul_right_cancel₀ hp
    calc
      _ = F * (blockCount hq a b * A * B) * (n.choose q : ℝ) := by ring
      _ = (C*A*B) * ((n.choose q : ℝ) * (q.factorial:ℝ) * ((n-q).factorial:ℝ)) := by
        rw [hN, hab]
        ring
      _ = _ := by rw [choose_scale n q hq]; ring
  rw [← mul_pow, Finset.prod_pow, ← div_pow]
  exact congrArg (fun z : ℝ => z^2) he

end PhotonicLXEB.Multi
end

namespace PhotonicLXEB.Multi

/-- Reindex the two-copy coincidence sum by the two block occupation vectors.
The square of the normalized fiber cardinality is the binomial product. -/
theorem weighted {m n q : ℕ} (hq : q ≤ n) :
    (∑ v ∈ occPatterns m n,
      ((((∏ i, (v i).factorial : ℕ):ℝ) / (n.factorial:ℝ)) ^ 2) *
        (((Finset.univ : Finset (Tup m n × Tup m n)).filter (fun x =>
          occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq))).card : ℝ)) =
    (∑ a ∈ occPatterns m q, ∑ b ∈ occPatterns m (n-q),
      ∏ i, ((Nat.choose (a i+b i) (a i) : ℝ)^2)) / (Nat.choose n q : ℝ)^2 := by
  simp_rw [pair_count hq, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hab : a+b ∈ occPatterns m n := by
    apply Finset.Nat.mem_antidiagonalTuple.mpr
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp ha,
      Finset.Nat.mem_antidiagonalTuple.mp hb, Nat.add_sub_of_le hq]
  rw [Finset.sum_eq_single_of_mem (a+b) hab]
  · rw [if_pos rfl]
    exact normalize hq a b ha hb
  · intro v _ hv
    rw [if_neg (Ne.symm hv), mul_zero]

end PhotonicLXEB.Multi

namespace PhotonicLXEB

open Matrix

def swapPrefix {m n q : ℕ} (hq : q ≤ n) (i : Tup m n) : Tup m q :=
  fun a => i (Fin.castLE hq a)

namespace SwapCount

variable {m n q : ℕ}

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

lemma occ_perm (i : Tup m n) (π : Equiv.Perm (Fin n)) : occ (i ∘ π) = occ i := by
  funext a
  apply Finset.card_bij (fun t _ => π t)
  · simp
  · exact fun _ _ _ _ h => π.injective h
  · intro t ht
    exact ⟨π.symm t, by simpa using ht, π.apply_symm_apply _⟩

lemma vec_perm (v : Fin m → ℕ) (i : Tup m n) (π : Equiv.Perm (Fin n)) :
    fockVec v (i ∘ π) = fockVec v i := by
  simp [fockVec, occ_perm]

lemma perm_left (π : Equiv.Perm (Fin n)) (X : Op m n) (i j : Tup m n) :
    (permOp (m:=m) π * X) i j = X (i ∘ π) j := by
  simp [Matrix.mul_apply, permOp, ite_mul]

lemma pf (π : Equiv.Perm (Fin n)) (v : Fin m → ℕ) :
    permOp π * fockProj v = fockProj (n := n) v := by
  apply Matrix.ext
  intro i j
  rw [perm_left]
  simp [fockProj, Matrix.vecMulVec, vec_perm]

lemma fp (π : Equiv.Perm (Fin n)) (v : Fin m → ℕ) :
    fockProj v * permOp π = fockProj (n := n) v := by
  apply Matrix.ext
  intro i j
  have he (k : Tup m n) : j = k ∘ π ↔ k = j ∘ π.symm := by
    constructor
    · intro hk
      rw [hk]
      funext a
      simp
    · intro hk
      rw [hk]
      funext a
      simp
  simp only [Matrix.mul_apply, permOp, Matrix.of_apply, he, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [fockProj, Matrix.vecMulVec, vec_perm]

lemma avg (X : Op m n) :
    (n.factorial : ℂ)⁻¹ • (∑ _π : Equiv.Perm (Fin n), X) = X := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀]
  exact_mod_cast Nat.factorial_ne_zero n

lemma sym_fock (v : Fin m → ℕ) :
    symProj m n * fockProj v = fockProj v ∧ fockProj v * symProj m n = fockProj v := by
  unfold symProj
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  simp_rw [pf, fp, avg]
  exact ⟨trivial,trivial⟩

lemma reduce_trace (v : Fin m → ℕ) :
    trace (bswap m n q * otimes (fockProj v) (fockProj v)) =
      trace (swapProd m n q * otimes (fockProj v) (fockProj v)) := by
  have h := sym_fock (n:=n) v
  unfold bswap
  rw [Matrix.mul_assoc, mul_otimes, h.1, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, mul_otimes, h.2]

end SwapCount
end PhotonicLXEB

namespace PhotonicLXEB.SwapCount

open Matrix

variable {m n q : ℕ}

def mix (q : ℕ) (x y : Tup m n) : Tup m n :=
  fun a => if a.val < q then y a else x a

def flipIndex (h : q < n) : Equiv.Perm (Fin (2*n)) :=
  Equiv.swap ⟨q,by omega⟩ ⟨q+n,by omega⟩

lemma flip_glue (h : q < n) (i j : Tup m n) :
    glue (mix q i j) (mix q j i) ∘ flipIndex h =
      glue (mix (q+1) i j) (mix (q+1) j i) := by
  funext a
  by_cases hx : a.val = q
  · have ha : a = (⟨q, by omega⟩ : Fin (2*n)) := Fin.ext hx
    rw [ha]
    simp [flipIndex, glue, mix, h, show ¬ q + n < n by omega]
  by_cases hy : a.val = q+n
  · have ha : a = (⟨q+n,by omega⟩ : Fin (2*n)) := Fin.ext hy
    rw [ha]
    simp [flipIndex, glue, mix, h, show ¬ q + n < n by omega]
  have hfixed : flipIndex h a = a := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro e
    · exact hx (congrArg Fin.val e)
    · exact hy (congrArg Fin.val e)
  rw [Function.comp_apply, hfixed]
  simp only [glue, mix]
  split <;> split_ifs <;> first | rfl | omega

def partialSwaps (m : ℕ) (hq : q ≤ n) : Op m (2*n) :=
  ((List.finRange q).map fun a => permOp (m:=m) (flipIndex (lt_of_lt_of_le a.isLt hq))).prod

lemma partial_step (h : q < n) :
    partialSwaps m (Nat.succ_le_iff.mpr h) =
    partialSwaps m h.le * permOp (flipIndex h) := by
  simp only [partialSwaps, List.finRange_succ_last, List.map_append, List.map_map,
    List.map_singleton, List.prod_append, List.prod_singleton]
  rfl

lemma swapped_entry (hq : q ≤ n) (i j : Tup m n) (A : Op m (2*n)) (k : Tup m (2*n)) :
    (partialSwaps m hq * A) (glue i j) k =
    A (glue (mix q i j) (mix q j i)) k := by
  induction q generalizing A with
  | zero =>
    have hz (a b : Tup m n) : mix 0 a b = a := by ext t; simp [mix]
    simp [partialSwaps, hz]
  | succ q ih =>
    have h : q < n := hq
    rw [partial_step h, Matrix.mul_assoc, ih h.le, perm_left, flip_glue]

lemma swap_entry (hq : q ≤ n) (i j : Tup m n) (A : Op m (2*n)) (k : Tup m (2*n)) :
    (swapProd m n q * A) (glue i j) k =
    A (glue (mix q i j) (mix q j i)) k := by
  have helper (r : ℕ) (hr : r ≤ n) (e : r = q) :
      partialSwaps m hr = partialSwaps m hq := by subst r; rfl
  have h : swapProd m n q = partialSwaps m hq :=
    helper (min q n) (min_le_right _ _) (min_eq_left hq)
  rw [h, swapped_entry]

end PhotonicLXEB.SwapCount

namespace PhotonicLXEB.SwapCount

variable {m n q : ℕ}

lemma prefix_card (hq : q ≤ n) (i : Tup m n) (t : Fin m) :
    occ (swapPrefix hq i) t =
    ∑ a : Fin n, if a.val < q then (if i a = t then (1:ℕ) else 0) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_boole, Nat.cast_id]
  unfold occ
  refine Finset.card_bij (fun a _ => Fin.castLE hq a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact ⟨a.isLt,ha⟩
  · intro a _ b _ hab
    exact Fin.ext (congrArg (@Fin.val n) hab)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.val,hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.2⟩,rfl⟩

lemma full_card (i : Tup m n) (t : Fin m) :
    occ i t = ∑ a : Fin n, if i a = t then 1 else 0 := by
  simp [occ]

lemma balance (hq : q ≤ n) (i j : Tup m n) (t : Fin m) :
    occ (mix q i j) t + occ (swapPrefix hq i) t =
    occ i t + occ (swapPrefix hq j) t := by
  rw [prefix_card hq i, prefix_card hq j, full_card (mix q i j), full_card i,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _
  by_cases h : a.val < q <;> simp [mix,h,add_comm]

lemma mix_iff (hq : q ≤ n) {i j : Tup m n} {v : Fin m → ℕ} (hi : occ i = v) :
    occ (mix q i j) = v ↔ occ (swapPrefix hq i) = occ (swapPrefix hq j) := by
  constructor
  · intro h
    funext t
    have e := balance hq i j t
    rw [h,hi] at e
    exact Nat.add_left_cancel e
  · intro h
    funext t
    have e := balance hq i j t
    rw [h,hi] at e
    exact Nat.add_right_cancel e

end PhotonicLXEB.SwapCount

namespace PhotonicLXEB

open Matrix

namespace SwapCount

variable {m n q : ℕ}

noncomputable def mass (n : ℕ) (v : Fin m → ℕ) : ℂ :=
  ((∏ i, (v i).factorial : ℕ) : ℂ) / (n.factorial : ℂ)

lemma fock_entry (v : Fin m → ℕ) (i j : Tup m n) :
    fockProj v i j = if occ i = v ∧ occ j = v then mass n v else 0 := by
  classical
  by_cases hi : occ i = v
  · by_cases hj : occ j = v
    · let r : ℝ := (∏ x, ((v x).factorial : ℝ)) / (n.factorial : ℝ)
      have hr : 0 ≤ r := by unfold r; positivity
      have e : (↑(Real.sqrt r) : ℂ) * ↑(Real.sqrt r) = mass n v := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
        simp [r, mass]
      simp only [fockProj, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, fockVec,
        hi, hj, if_true, and_self, Complex.star_def, Complex.conj_ofReal]
      exact e
    · simp [fockProj, Matrix.vecMulVec, fockVec, hj]
  · simp [fockProj, Matrix.vecMulVec, fockVec, hi]

lemma summand (hq : q ≤ n) (v : Fin m → ℕ) (i j : Tup m n) :
    (swapProd m n q * otimes (fockProj (n:=n) v) (fockProj (n:=n) v)) (glue i j) (glue i j) =
    if occ i = v ∧ occ j = v ∧ occ (swapPrefix hq i) = occ (swapPrefix hq j)
    then mass n v ^ 2 else 0 := by
  rw [swap_entry hq]
  simp only [otimes, Matrix.of_apply, fst_glue, snd_glue, fock_entry]
  by_cases hi : occ i = v
  · by_cases hj : occ j = v
    · simp only [mix_iff hq hi, mix_iff hq hj]
      by_cases he : occ (swapPrefix hq i) = occ (swapPrefix hq j)
      · simp [hi,hj,he,pow_two]
      · simp [hi,hj,he,Ne.symm he]
    · simp [hj]
  · simp [hi]

end SwapCount

open SwapCount

theorem bswap_fock_trace {m n q : ℕ} (hq : q ≤ n) (v : Fin m → ℕ) :
    Matrix.trace (bswap m n q * otimes (fockProj (n:=n) v) (fockProj (n:=n) v)) =
      ((((∏ i, (v i).factorial : ℕ):ℂ) / (n.factorial:ℂ)) ^ 2) *
       (((Finset.univ : Finset (Tup m n × Tup m n)).filter
         (fun x => occ x.1 = v ∧ occ x.2 = v ∧ occ (swapPrefix hq x.1) = occ (swapPrefix hq x.2))).card : ℂ) := by
  classical
  rw [reduce_trace]
  let X := swapProd m n q * otimes (fockProj (n:=n) v) (fockProj (n:=n) v)
  change (∑ i, X i i) = _
  rw [← Equiv.sum_comp (splitCopies m n).symm (fun i => X i i)]
  change (∑ x : Tup m n × Tup m n, X (glue x.1 x.2) (glue x.1 x.2)) = _
  unfold X
  simp_rw [summand hq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

end PhotonicLXEB

open MvPowerSeries
noncomputable section
namespace PhotonicFormal

abbrev I := Fin 2 →₀ ℕ
abbrev S (R : Type) := MvPowerSeries (Fin 2) R
variable {R : Type} [Field R]

def deg (s : I) : ℕ := s 0 + s 1

/-- Euler operator, diagonal in the total-degree grading. -/ 
def E (f : S R) : S R := fun s => (deg s : R) * f s

def F (R : Type) [Field R] : S R := fun s => ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2

def H (R : Type) [Field R] : S R := fun s => ((s 0 : R) - (s 1 : R)) * F R s

lemma ec (s : I) (f : S R) : coeff s (E f) = (deg s : R) * coeff s f := rfl

lemma e_add (f g : S R) : E (f+g) = E f + E g := by
  ext s
  simp only [ec, map_add, mul_add]

lemma e_sub (f g : S R) : E (f-g) = E f - E g := by
  ext s
  simp only [ec, map_sub, mul_sub]

lemma e_mul (f g : S R) : E (f*g) = E f * g + f * E g := by
  ext s
  rw [ec, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ h
  have h' : a+b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  subst s
  simp only [ec, deg, Finsupp.add_apply, Nat.cast_add]
  ring


lemma e_X (i : Fin 2) : E (X i : S R) = X i := by
  ext s
  rw [ec,coeff_X]
  split
  next h =>
    subst s
    fin_cases i <;> simp [deg]
  next => simp

lemma e_one : E (1 : S R) = 0 := by
  ext s
  rw [ec,coeff_one,map_zero]
  split
  next h => subst s; simp [deg]
  next => simp

lemma shift (s : I) (i : Fin 2) (f : S R) :
    coeff s (X i * f) = if s i = 0 then 0 else coeff (s - Finsupp.single i 1) f := by
  rw [coeff_mul]
  by_cases h : s i = 0
  · rw [if_pos h]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hm
    have eq : a+b=s := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
    have ha : a ≠ Finsupp.single i 1 := by
      intro bad
      subst a
      rw [← eq, Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    simp [coeff_X, ha]
  · rw [if_neg h]
    have hx : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h)
    rw [Finset.sum_eq_single_of_mem (Finsupp.single i 1, s - Finsupp.single i 1)]
    · simp [coeff_X]
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le hx)
    · rintro ⟨a,b⟩ hm hn
      have eq : a+b=s := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
      have ha : a ≠ Finsupp.single i 1 := by
        intro bad
        subst a
        exact hn (by rw [← eq, add_tsub_cancel_left])
      simp [coeff_X, ha]

lemma choose_up (a b : ℕ) :
    ((a+b).choose a : R) * (a+b+1 : R) = ((a+(b+1)).choose a : R) * (b+1:R) := by
  have t := Nat.choose_mul_succ_eq (a+b) a
  rw [show a+b+1-a=b+1 by omega, Nat.add_assoc] at t
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_assoc] using
    congrArg (fun n : ℕ => (n:R)) t

lemma choose_right (a b : ℕ) :
    ((a+b).choose a : R) * (a+b+1 : R) = (((a+1)+b).choose (a+1) : R) * (a+1:R) := by
  rw [Nat.choose_symm_add, Nat.choose_symm_add (a:=a+1) (b:=b),
    Nat.add_comm a b, Nat.add_comm (a+1) b, add_comm (a:R) b]
  exact choose_up b a

lemma fc (s : I) : coeff s (F R) = ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2 := rfl

lemma hc (s : I) : coeff s (H R) = ((s 0 : R) - s 1) * coeff s (F R) := rfl

/-- The two contiguous relations after clearing the square of the total degree. -/
lemma shift_sq (s : I) (i : Fin 2) :
    (deg s : R)^2 * coeff s (X i * F R) = (s i : R)^2 * coeff s (F R) := by
  rw [shift]
  split
  next h => simp [h]
  next h =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    fin_cases i
    · change s 0 = k + 1 at hk
      simp only [Fin.zero_eta, Fin.isValue, fc, deg, Finsupp.tsub_apply, hk,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0),
        Nat.add_sub_cancel, tsub_zero, Nat.cast_add, Nat.cast_one]
      rw [← mul_pow,← mul_pow]
      congr 1
      rw [mul_comm, show (k:R)+1+s 1=k+s 1+1 by ring, choose_right, mul_comm]
    · change s 1 = k + 1 at hk
      simp only [Fin.mk_one, Fin.isValue, fc, deg, Finsupp.tsub_apply, hk,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1),
        Nat.add_sub_cancel, tsub_zero, Nat.cast_add, Nat.cast_one]
      rw [← mul_pow,← mul_pow]
      congr 1
      rw [mul_comm, ← add_assoc, choose_up, mul_comm]

lemma shift_hx (s : I) :
    coeff s (X 0 * H R) = ((s 0:R) - s 1 - 1) * coeff s (X 0 * F R) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [hc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma shift_hy (s : I) :
    coeff s (X 1 * H R) = ((s 0:R) - s 1 + 1) * coeff s (X 1 * F R) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [hc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma shift_e (s : I) (i : Fin 2) :
    coeff s (X i * E (F R)) = ((deg s:R)-1) * coeff s (X i * F R) := by
  have hy := ec s (X i * F R)
  rw [e_mul, e_X, map_add] at hy
  linear_combination hy

variable [CharZero R]

lemma deg_ne {s : I} (hs : s ≠ 0) : (deg s : R) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  intro h
  have ha : s 0 = 0 := by unfold deg at h; omega
  have hb : s 1 = 0 := by unfold deg at h; omega
  apply hs
  ext i
  fin_cases i <;> simp [ha,hb]

/-- The signed-degree series removes one factor of the total degree. -/
lemma H_eq :
    H R = (X 0 - X 1) * (E (F R) + F R) := by
  ext s
  simp only [hc,sub_mul,mul_add,map_sub,map_add,shift_e]
  by_cases hs : s = 0
  · subst s
    simp [shift]
  apply mul_left_cancel₀ (pow_ne_zero 2 (deg_ne hs : (deg s : R) ≠ 0))
  have hx := shift_sq (R:=R) s 0
  have hy := shift_sq (R:=R) s 1
  simp only [deg,Nat.cast_add] at hx hy ⊢
  linear_combination -((s 0:R)+s 1) * hx + ((s 0:R)+s 1) * hy

/-- An independent combination of the contiguous relations, linear in the Euler derivative. -/
lemma E_eq :
    E (F R) = (X 0 + X 1) * (E (F R) + E (F R) + F R) - (X 0 - X 1) * H R := by
  ext s
  simp only [add_mul,sub_mul,mul_add,map_sub,map_add,ec,shift_e,shift_hx,shift_hy]
  by_cases hs : s = 0
  · subst s
    simp [shift,deg]
  apply mul_left_cancel₀ (pow_ne_zero 2 (deg_ne hs : (deg s : R) ≠ 0))
  have hx := shift_sq (R:=R) s 0
  have hy := shift_sq (R:=R) s 1
  simp only [deg,Nat.cast_add] at hx hy ⊢
  linear_combination -((s 0:R)+3*s 1) * hx - (3*(s 0:R)+s 1) * hy

def Q (R : Type) [Field R] : S R :=
  1 - (X 0 + X 1) - (X 0 + X 1) + (X 0 - X 1)*(X 0 - X 1)

/-- Eliminate the signed degree to see that the product has no positive homogeneous terms. -/
lemma e_zero : E ((F R)^2 * Q R) = 0 := by
  have h := E_eq (R:=R)
  rw [H_eq] at h
  simp only [Q,pow_two,e_add,e_sub,e_mul,e_X,e_one]
  linear_combination 2 * F R * h

lemma eq_one (f : S R) (he : E f = 0) (hc0 : constantCoeff f = 1) : f = 1 := by
  ext s
  rw [coeff_one]
  split
  next h =>
    subst s
    rw [coeff_zero_eq_constantCoeff]
    exact hc0
  next h =>
    have hz := ec s f
    rw [he,map_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (deg_ne h)

theorem identity (R : Type) [Field R] [CharZero R] :
    (let F : MvPowerSeries (Fin 2) R := fun s => ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2
     F ^ 2 * (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2) = 1) := by
  have hq : (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2 : S R) = Q R := by
    unfold Q
    ring
  dsimp only
  rw [hq]
  apply eq_one _ e_zero
  have hF : constantCoeff (F R) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, fc]
    simp
  simp [Q,hF]

end PhotonicFormal
end
noncomputable section
namespace PhotonicFormal

def J (f : S ℝ) : S ℝ := fun s => ((s 0:ℝ) - s 1) * f s

lemma jc (s : I) (f : S ℝ) : coeff s (J f) = ((s 0:ℝ)-s 1) * coeff s f := rfl

lemma j_mul (f g : S ℝ) : J (f*g) = J f * g + f * J g := by
  ext s
  rw [jc, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ h
  have h' : a+b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  subst s
  simp only [jc, Finsupp.add_apply, Nat.cast_add]
  ring

lemma j_one : J 1 = 0 := by
  ext s
  rw [jc,coeff_one,map_zero (coeff s)]
  split
  next h => subst s; simp
  next => simp

lemma E_power (m : ℕ) :
    E ((F ℝ)^m) = (X 0 + X 1) * (E ((F ℝ)^m) + E ((F ℝ)^m) + m • ((F ℝ)^m)) -
      (X 0 - X 1) * J ((F ℝ)^m) := by
  induction m with
  | zero => simp [e_one,j_one]
  | succ m ih =>
    have h : E (F ℝ) = (X 0 + X 1) * (E (F ℝ)+E (F ℝ)+F ℝ) -
        (X 0 - X 1) * J (F ℝ) := E_eq
    rw [pow_succ,e_mul,j_mul]
    simp only [nsmul_eq_mul,Nat.cast_succ] at ih ⊢
    linear_combination F ℝ * ih + ((F ℝ)^m) * h

lemma xj (s : I) (f : S ℝ) :
    coeff s (X 0 * J f) = ((s 0:ℝ) - s 1 - 1) * coeff s (X 0 * f) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [jc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma yj (s : I) (f : S ℝ) :
    coeff s (X 1 * J f) = ((s 0:ℝ) - s 1 + 1) * coeff s (X 1 * f) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [jc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma xe (s : I) (i : Fin 2) (f : S ℝ) :
    coeff s (X i * E f) = ((deg s:ℝ)-1) * coeff s (X i * f) := by
  have hy := ec s (X i * f)
  rw [e_mul,e_X,map_add] at hy
  linear_combination hy

theorem pow_rec (k : ℕ) (s : I) :
    (deg s:ℝ) * coeff s ((F ℝ)^(k+1)) =
      ((deg s:ℝ)+k+2*s 1) * coeff s (X 0 * (F ℝ)^(k+1)) +
      ((deg s:ℝ)+k+2*s 0) * coeff s (X 1 * (F ℝ)^(k+1)) := by
  rw [← ec,E_power]
  simp only [add_mul,sub_mul,mul_add,mul_smul_comm,map_add,map_sub,map_nsmul,
    xj,yj,xe,deg]
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

def rise (a : ℝ) (k : ℕ) := (ascPochhammer ℝ k).eval a

lemma rise_step (a : ℝ) (k : ℕ) : rise a (k+1) = rise a k * (a+k) := by
  simp [rise,ascPochhammer_succ_right]

lemma rise_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rise a k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise_step]
    positivity

def P (k a b : ℕ) : ℝ :=
  ((a+b+k).choose (a+b) : ℝ) * ((a+b).choose a : ℝ) *
    rise (1+(k:ℝ)/2) (a+b) / (rise (1+(k:ℝ)/2) a * rise (1+(k:ℝ)/2) b)

lemma P_symm (k a b : ℕ) : P k a b = P k b a := by
  unfold P
  rw [Nat.choose_symm_add (a:=a) (b:=b), Nat.add_comm a b, mul_comm (rise _ a)]

lemma choose_comp (k a b : ℕ) :
    ((a+b:ℝ)+1+k) * ((a+b+k).choose (a+b) : ℝ) * ((a+b).choose a : ℝ) =
      ((a:ℝ)+1) * ((a+b+1+k).choose (a+b+1) : ℝ) * ((a+b+1).choose (a+1) : ℝ) := by
  have h := choose_right (R:=ℝ) (a+b) k
  have g := choose_right (R:=ℝ) a b
  rw [show a+1+b=a+b+1 by omega] at g
  simp only [Nat.cast_add] at h
  linear_combination ((a+b).choose a : ℝ) * h + ((a+b+1+k).choose (a+b+1) : ℝ) * g


lemma step_aux (u v p q x y r s t : ℝ) (h : u*p = v*q) (hy : y ≠ 0) :
    u*x * (p*r / (s*t)) = v*y * (q*(r*x) / (s*y*t)) := by
  rw [show s*y*t = (s*t)*y by ring, ← div_div (q * (r*x)) (s*t) y, mul_assoc v, mul_div_cancel₀ _ hy]
  simp only [div_eq_mul_inv]
  linear_combination x * r * ((s*t)⁻¹) * h

lemma P_step (k a b : ℕ) :
    ((a+b:ℝ)+1+k) * ((a+b:ℝ)+1+k/2) * P k a b =
      ((a:ℝ)+1) * ((a:ℝ)+1+k/2) * P k (a+1) b := by
  have h := choose_comp k a b
  unfold P
  rw [show a+1+b=a+b+1 by omega,rise_step,rise_step]
  simp only [Nat.cast_add]
  rw [show (a:ℝ)+b+1+k/2=1+k/2+(a+b:ℝ) by ring,
      show (a:ℝ)+1+k/2=1+k/2+(a:ℝ) by ring]
  apply step_aux
  · simpa only [mul_assoc] using h
  · positivity

lemma P_x (k a b : ℕ) :
    ((a+b:ℝ)+k) * ((a+b:ℝ)+k/2) * (if a = 0 then 0 else P k (a-1) b) =
      (a:ℝ) * ((a:ℝ)+k/2) * P k a b := by
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.cast_succ]
    rw [show (a:ℝ)+1+b=a+b+1 by ring]
    exact P_step k a b

lemma P_y (k a b : ℕ) :
    ((a+b:ℝ)+k) * ((a+b:ℝ)+k/2) * (if b = 0 then 0 else P k a (b-1)) =
      (b:ℝ) * ((b:ℝ)+k/2) * P k a b := by
  rw [P_symm k a (b-1),P_symm k a b,add_comm (a:ℝ) b]
  exact P_x k b a

lemma P_rec (k a b : ℕ) (hn : 0 < a+b) :
    (a+b:ℝ) * P k a b =
      ((a+b:ℝ)+k+2*b) * (if a=0 then 0 else P k (a-1) b) +
      ((a+b:ℝ)+k+2*a) * (if b=0 then 0 else P k a (b-1)) := by
  have h : (0:ℝ)<a+b := by exact_mod_cast hn
  apply mul_left_cancel₀ (show ((a+b:ℝ)+k) * ((a+b:ℝ)+k/2) ≠ 0 by positivity)
  linear_combination -((a+b:ℝ)+k+2*b) * P_x k a b - ((a+b:ℝ)+k+2*a) * P_y k a b

theorem coeff_P (k : ℕ) (s : I) :
    coeff s ((F ℝ)^(k+1)) = P k (s 0) (s 1) := by
  induction s using (measure deg).wf.induction with
  | h s ih =>
    by_cases hzero : s = 0
    · subst s
      have hF : constantCoeff (F ℝ) = 1 := by
        rw [← coeff_zero_eq_constantCoeff,fc]
        simp
      rw [coeff_zero_eq_constantCoeff, map_pow, hF]
      simp [P,rise]
    have hn : 0 < s 0 + s 1 := by
      apply Nat.pos_of_ne_zero
      intro hz
      apply deg_ne hzero (R:=ℝ)
      simp [deg,hz]
    have hx : coeff s (X 0 * (F ℝ)^(k+1)) =
        if s 0 = 0 then 0 else P k (s 0-1) (s 1) := by
      rw [shift]
      split
      next => rfl
      next h =>
        have lt : deg (s - Finsupp.single 0 1) < deg s := by
          simp [deg,Finsupp.tsub_apply]
          omega
        rw [ih _ lt]
        simp [Finsupp.tsub_apply]
    have hy : coeff s (X 1 * (F ℝ)^(k+1)) =
        if s 1 = 0 then 0 else P k (s 0) (s 1-1) := by
      rw [shift]
      split
      next => rfl
      next h =>
        have lt : deg (s - Finsupp.single 1 1) < deg s := by
          simp [deg,Finsupp.tsub_apply]
          omega
        rw [ih _ lt]
        simp [Finsupp.tsub_apply]
    apply mul_left_cancel₀ (deg_ne hzero (R:=ℝ))
    rw [pow_rec,hx,hy]
    simpa only [deg,Nat.cast_add] using (P_rec k (s 0) (s 1) hn).symm

theorem coeff_pow (m : ℕ) (hm : 1 ≤ m) (s : I) :
    coeff s ((F ℝ)^m) = (Nat.choose (deg s + m - 1) (deg s) : ℝ) *
      (Nat.choose (deg s) (s 0) : ℝ) * rise (((m:ℝ)+1)/2) (deg s) /
      (rise (((m:ℝ)+1)/2) (s 0) * rise (((m:ℝ)+1)/2) (s 1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.succ_eq_add_one, coeff_P]
  rw [show deg s + (k + 1) - 1 = deg s + k by omega]
  rw [show (((↑(k+1:ℕ):ℝ)+1)/2)=1+(k:ℝ)/2 by push_cast; ring]
  rfl
end PhotonicFormal
end

namespace PhotonicFormal

theorem normalizing_coeff (m n : ℕ) (hm : 1 ≤ m) (t : I)
    (ht : t 0 = n) (ht' : t 1 = 0) :
    coeff t ((F ℝ)^m) = (Nat.choose (n+m-1) n : ℝ) := by
  have hpos := rise_pos (a:=((m:ℝ)+1)/2) (by positivity) n
  rw [coeff_pow m hm, deg, ht,ht',Nat.add_zero,Nat.choose_self,Nat.cast_one,mul_one,
    show rise (((m:ℝ)+1)/2) 0 = 1 by simp [rise],mul_one,mul_div_cancel_right₀ _ hpos.ne']

lemma cancel_coeff (d c a b : ℝ) (hd : d ≠ 0) (hc : c ≠ 0) :
    d⁻¹ * (d*c*a/b/c^2) = 1/c*a/b := by
  by_cases hb : b = 0
  · simp [hb]
  field_simp

theorem normalized (m n q : ℕ) (hm : 1 ≤ m) (hq : q ≤ n)
    (s t : I) (hs : s 0 = q) (hs' : s 1 = n-q) (ht : t 0 = n) (ht' : t 1 = 0) :
    (coeff t ((F ℝ)^m))⁻¹ * (coeff s ((F ℝ)^m) / (Nat.choose n q : ℝ)^2) =
       1 / (Nat.choose n q : ℝ) * rise (((m:ℝ)+1)/2) n /
         (rise (((m:ℝ)+1)/2) q * rise (((m:ℝ)+1)/2) (n-q)) := by
  rw [normalizing_coeff m n hm t ht ht',coeff_pow m hm,deg,hs,hs',Nat.add_sub_of_le hq]
  apply cancel_coeff
  · exact_mod_cast (Nat.choose_pos (show n ≤ n+m-1 by omega)).ne'
  · exact_mod_cast (Nat.choose_pos hq).ne'

end PhotonicFormal

namespace PhotonicFormal
open Finset PhotonicLXEB
noncomputable section
def xy (a b : ℕ) : I := Finsupp.equivFunOnFinite.symm ![a,b]
@[simp] lemma xy0 (a b : ℕ) : xy a b 0 = a := by simp [xy]
@[simp] lemma xy1 (a b : ℕ) : xy a b 1 = b := by simp [xy]

lemma sum_coord {m : ℕ} (l : Fin m →₀ I) (i : Fin 2) :
    (∑ j, l j) i = ∑ j, l j i := Finsupp.finsetSum_apply _ _ _

lemma expansion (m q r : ℕ) :
    coeff (xy q r) ((F ℝ)^m) =
      ∑ a ∈ occPatterns m q, ∑ b ∈ occPatterns m r, ∏ i, ((Nat.choose (a i+b i) (a i) : ℝ)^2) := by
  classical
  have hp : (F ℝ)^m = ∏ _ : Fin m, F ℝ := by simp
  rw [hp, MvPowerSeries.coeff_prod, ← Finset.sum_product']
  refine Finset.sum_bij' (fun l _ => (fun i => l i 0, fun i => l i 1))
    (fun p _ => Finsupp.equivFunOnFinite.symm (fun i => xy (p.1 i) (p.2 i))) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    have he := (mem_finsuppAntidiag.mp hl).1
    simp only [mem_product, occPatterns, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨by rw [← sum_coord,he,xy0],by rw [← sum_coord,he,xy1]⟩
  · rintro ⟨a,b⟩ hp
    simp only [mem_product,occPatterns,Finset.Nat.mem_antidiagonalTuple] at hp
    refine mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩
    apply Finsupp.ext
    intro i
    rw [sum_coord]
    fin_cases i <;> simp [hp.1,hp.2]
  · intro l _
    apply Finsupp.ext
    intro j
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp
  · rintro ⟨a,b⟩ _
    simp
  · intro l _
    exact Finset.prod_congr rfl fun i _ => rfl

lemma card_of_expansion (m n : ℕ) :
    coeff (xy n 0) ((F ℝ)^m) = ((occPatterns m n).card : ℝ) := by
  rw [expansion]
  simp [occPatterns, Finset.Nat.antidiagonalTuple_zero_right]

end
end PhotonicFormal

open Matrix PhotonicLXEB PhotonicFormal

theorem p9_trace (m n q : ℕ) (hm : 1 ≤ m) (hq : q ≤ n) :
    (bswap m n q * Dmn m n).trace =
      (((1 / (Nat.choose n q : ℝ)) * poch (((m : ℝ) + 1) / 2) n /
        (poch (((m : ℝ) + 1) / 2) q * poch (((m : ℝ) + 1) / 2) (n - q)) : ℝ) : ℂ) := by
  have h := normalized m n q hm hq (xy q (n-q)) (xy n 0)
    (xy0 ..) (xy1 ..) (xy0 ..) (xy1 ..)
  rw [card_of_expansion, expansion, ← PhotonicLXEB.Multi.weighted (m:=m) hq] at h
  have hc := congrArg Complex.ofReal h
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_one] at hc
  rw [Dmn, mul_smul_comm, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp_rw [bswap_fock_trace hq]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one]
  exact hc

namespace PhotonicLXEB.Collision
open Finset
noncomputable section

/-- Alternating binomial transform on a homogeneous diagonal. -/
def alt (k : ℕ) (f : ℕ → ℕ → ℂ) : ℂ :=
  ∑ s ∈ range (k+1), ((k.choose s : ℂ) * (-1:ℂ)^s) * f s (k-s)

/-- Pascal's rule once, with the index-zero boundary term. -/
lemma step (k : ℕ) (f : ℕ → ℕ → ℂ) :
    alt (k+1) f = alt k (fun s t => f s (t+1) - f (s+1) t) := by
  let g (s : ℕ) := ((k.choose s : ℂ) * (-1:ℂ)^s) * f s (k-s+1)
  let h (s : ℕ) := ((k.choose s : ℂ) * (-1:ℂ)^s) * f (s+1) (k-s)
  have eq (s : ℕ) (hs : s ∈ range (k+1)) :
      (((k+1).choose (s+1) : ℂ) * (-1:ℂ)^(s+1)) * f (s+1) (k+1-(s+1)) =
        g (s+1) - h s := by
    have hsk := mem_range.mp hs
    unfold g h
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, Nat.add_sub_add_right]
    by_cases e : k = s
    · subst k
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s), Nat.cast_zero]
      ring
    · rw [show k-(s+1)+1 = k-s by omega]; ring
  have hz : g (k+1) = 0 := by simp [g]
  have total := sum_range_succ' g (k+1)
  rw [sum_range_succ, hz, add_zero] at total
  unfold alt
  rw [sum_range_succ', sum_congr rfl eq, sum_sub_distrib]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero]
  have he : f 0 (k+1) = g 0 := by simp [g]
  rw [he]
  simp only [mul_sub, sum_sub_distrib]
  change (∑ s ∈ range (k+1), g (s+1)) - (∑ s ∈ range (k+1), h s) + g 0 =
    (∑ s ∈ range (k+1), g s) - ∑ s ∈ range (k+1), h s
  rw [total]
  abel

def fact (a s t : ℕ) : ℂ := ((a+s).factorial : ℂ) * ((a+t).factorial : ℂ)

lemma twice (a k s t : ℕ) (hst : s+t=k) :
    (fact a s (t+1+1) - fact a (s+1) (t+1)) -
      (fact a (s+1) (t+1) - fact a (s+1+1) t) =
      (2*(a:ℂ)+k+2) * (2*(a:ℂ)+k+3) * fact a s t - 4 * fact (a+1) s t := by
  subst k
  unfold fact
  rw [show a+1+s = a+s+1 by omega, show a+1+t = a+t+1 by omega]
  simp only [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem difference (a k : ℕ) :
    alt (k+2) (fact a) =
    (2*(a:ℂ)+k+2) * (2*(a:ℂ)+k+3) * alt k (fact a) - 4 * alt k (fact (a+1)) := by
  rw [step,step]
  unfold alt
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro s hs
  have hsk := mem_range.mp hs
  dsimp only
  rw [twice a k s (k-s) (by omega)]
  ring

theorem alternate_even (a r : ℕ) :
    alt (2*r) (fact a) = (a.factorial:ℂ) * ((2*r).factorial:ℂ) * ((a+r).factorial:ℂ) / r.factorial := by
  induction r generalizing a with
  | zero => simp [alt,fact]
  | succ r ih =>
    rw [Nat.mul_succ,difference,ih,ih]
    rw [show a+1+r = a+r+1 by omega, show a+r.succ = a+r+1 by omega, show 2*r+2 = 2*r+1+1 by omega]
    simp only [Nat.factorial_succ,Nat.cast_succ,Nat.cast_mul,Nat.cast_add]
    have hr : (r:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero r)
    have hf : (r.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
    field_simp
    ring

end
end PhotonicLXEB.Collision

namespace PhotonicLXEB.Collision
open Finset

lemma fnz (a : ℕ) : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos a).ne'

lemma chooseC {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℂ) = n.factorial / ((k.factorial:ℂ) * (n-k).factorial) := by
  apply (eq_div_iff (mul_ne_zero (fnz k) (fnz _))).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

theorem series_alt (n k : ℕ) (hk : k ≤ n) :
    (∑ s ∈ range (k+1), ((k.choose s : ℂ) * (-1:ℂ)^s) *
      ((2*n-k).choose (n-s) : ℂ)⁻¹) =
    alt k (fact (n-k)) / ((2*n-k).factorial:ℂ) := by
  unfold alt
  rw [sum_div]
  refine sum_congr rfl ?_
  intro s hs
  have hsk := mem_range.mp hs
  rw [chooseC (show n-s ≤ 2*n-k by omega), inv_div]
  unfold fact
  rw [show 2*n-k-(n-s) = n-k+s by omega,show n-k+(k-s) = n-s by omega]
  ring

theorem evaluation (n r : ℕ) (hr : 2*r ≤ n) :
    (n.choose (2*r) : ℂ) *
      (∑ s ∈ range (2*r+1), (((2*r).choose s : ℂ) * (-1:ℂ)^s) *
        ((2*n-2*r).choose (n-s) : ℂ)⁻¹) =
    (n.choose r : ℂ) / ((2*n-2*r).choose (n-r) : ℂ) := by
  rw [series_alt n (2*r) hr, alternate_even, chooseC hr,
    chooseC (show r ≤ n by omega), chooseC (show n-r ≤ 2*n-2*r by omega),
    show n-2*r+r = n-r by omega, show 2*n-2*r-(n-r) = n-r by omega]
  have h₁ := fnz (2*r)
  have h₂ := fnz (n-2*r)
  have h₃ := fnz (n-r)
  have h₄ := fnz (2*n-2*r)
  have h₅ := fnz r
  field_simp

end PhotonicLXEB.Collision

namespace PhotonicLXEB.BetaCore

noncomputable def P (a : ℝ) (j : ℕ) : ℂ := (poch a j : ℂ)

@[simp] lemma p_zero (a : ℝ) : P a 0 = 1 := by
  simp [P, poch]

lemma p_step (a : ℝ) (j : ℕ) : P a (j+1) = P a j * ((a:ℂ)+j) := by
  simp [P, poch, ascPochhammer_succ_right, Polynomial.eval_mul, mul_comm, add_comm]

lemma p_ne {a : ℝ} (ha : 0 < a) (j : ℕ) : P a j ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [p_step]
    apply mul_ne_zero ih
    exact_mod_cast (show a + (j:ℝ) ≠ 0 by positivity)

end PhotonicLXEB.BetaCore

namespace PhotonicLXEB.BetaCore
open Collision
noncomputable section

def mu (a : ℝ) (i : ℕ) : ℂ := (i.factorial : ℂ) / P a i

def B (a : ℝ) (N k : ℕ) : ℂ :=
  alt k (fun s t => mu a (N+s) * mu a (N+t))

def rhs (a : ℝ) (N r : ℕ) : ℂ :=
  (N.factorial:ℂ) * ((N+r).factorial:ℂ) * ((2*r).factorial:ℂ) * P (a-1) r /
    ((r.factorial:ℂ) * P a (N+2*r) * P a (N+r))

end
end PhotonicLXEB.BetaCore

namespace PhotonicLXEB.BetaCore

private lemma pascal_div (N : ℕ) (f : ℕ → ℂ) :
    (∑ t ∈ Finset.range (N+1+1), ((N+1).choose t : ℂ) / f t) =
      (∑ t ∈ Finset.range (N+1), (N.choose t : ℂ) / f (t+1)) +
      (∑ t ∈ Finset.range (N+1), (N.choose t : ℂ) / f t) := by
  have tail := Finset.sum_range_succ' (fun t => (N.choose t : ℂ) / f t) (N+1)
  rw [Finset.sum_range_succ] at tail
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N), Nat.cast_zero, zero_div,
    add_zero, Nat.choose_zero_right, Nat.cast_one] at tail
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_div, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one]
  rw [tail]
  simp only [Nat.succ_eq_add_one]
  abel

theorem inner_beta {a : ℝ} (ha : 0 < a) (N i j : ℕ) :
    (∑ t ∈ Finset.range (N+1), (N.choose t : ℂ) / (P a (i+t) * P a (j+(N-t)))) =
      P (2*a + (N:ℝ) + i + j - 1) N / (P a (i+N) * P a (j+N)) := by
  induction N generalizing i j with
  | zero => simp
  | succ N ih =>
    have split :
        (∑ t ∈ Finset.range (N+1+1),
          ((N+1).choose t : ℂ) / (P a (i+t) * P a (j+(N+1-t)))) =
        (∑ t ∈ Finset.range (N+1),
          (N.choose t : ℂ) / (P a (i+1+t) * P a (j+(N-t)))) +
        (∑ t ∈ Finset.range (N+1),
          (N.choose t : ℂ) / (P a (i+t) * P a (j+1+(N-t)))) := by
      rw [pascal_div N (fun t => P a (i+t) * P a (j+(N+1-t)))]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [show i+(t+1) = i+1+t by omega, Nat.succ_sub_succ_eq_sub]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        rw [show j+(N+1-t) = j+1+(N-t) by omega]
    rw [split, ih (i+1) j, ih i (j+1)]
    let b := 2*a + (N:ℝ) + i + j
    rw [show 2*a + (N:ℝ) + ((i+1:ℕ):ℝ) + j - 1 = b by unfold b; push_cast; ring,
        show 2*a + (N:ℝ) + i + ((j+1:ℕ):ℝ) - 1 = b by unfold b; push_cast; ring,
        show 2*a + ((N+1:ℕ):ℝ) + i + j - 1 = b by unfold b; push_cast; ring,
        show i+1+N = i+N+1 by omega, show j+1+N = j+N+1 by omega, p_step b N]
    have hi := p_ne ha (i+N)
    have hj := p_ne ha (j+N)
    have hi' := p_ne ha (i+N+1)
    have hj' := p_ne ha (j+N+1)
    simp only [← Nat.add_assoc]
    field_simp
    rw [p_step a (i+N), p_step a (j+N)]
    unfold b
    push_cast
    ring

end PhotonicLXEB.BetaCore

namespace PhotonicLXEB.BetaCore

private theorem row_beta (a : ℝ) (n k s : ℕ) (hk : k ≤ n) (hs : s ≤ k) :
    (∑ q ∈ Finset.Icc s n, ((n.choose q : ℂ) * ((n-k).choose (q-s) : ℂ)) *
      ((1 / (n.choose q : ℂ)) * P a n / (P a q * P a (n-q)))) =
    P a n * ∑ t ∈ Finset.range (n-k+1),
      ((n-k).choose t : ℂ) / (P a (s+t) * P a (k-s+(n-k-t))) := by
  calc
    _ = ∑ q ∈ Finset.Icc s n,
        P a n * (((n-k).choose (q-s) : ℂ) / (P a q * P a (n-q))) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hpos := Nat.choose_pos (Finset.mem_Icc.mp hq).2
      have hne : (n.choose q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      conv_rhs => rw [← mul_one (P a n), ← mul_inv_cancel₀ hne]
      ring
    _ = ∑ q ∈ Finset.Icc s (n-k+s),
        P a n * (((n-k).choose (q-s) : ℂ) / (P a q * P a (n-q))) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        simp only [Finset.mem_Icc] at hq ⊢
        omega
      · intro q hq hq'
        simp only [Finset.mem_Icc] at hq hq'
        rw [Nat.choose_eq_zero_of_lt (show n-k < q-s by omega), Nat.cast_zero,
          zero_div, mul_zero]
    _ = _ := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun t _ => s+t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_range, Finset.mem_Icc] at ht ⊢
        omega
      · intro t _ u _ e
        exact Nat.add_left_cancel e
      · intro q hq
        simp only [Finset.mem_Icc] at hq
        exact ⟨q-s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        rw [show s+t-s = t by omega, show k-s+(n-k-t) = n-(s+t) by omega]

theorem bridge {a : ℝ} (ha : 0 < a) (n k : ℕ) (hk : k ≤ n) :
    (∑ q ∈ Finset.range (n+1), ((swapCoeff n k q : ℚ) : ℂ) *
      ((1 / (n.choose q : ℂ)) * P a n / (P a q * P a (n-q)))) =
    Young.lead n k * P a n * P (2*a+n-1) (n-k) * ∑ s ∈ Finset.range (k+1),
      ((k.choose s : ℂ) * (-1:ℂ)^s) * ((2*n-k).choose (n-s) : ℂ)⁻¹ /
        (P a (n-k+s) * P a (n-s)) := by
  have h := Young.join_coeff n k hk
    (fun q => (1 / (n.choose q : ℂ)) * P a n / (P a q * P a (n-q)))
  simp only [smul_eq_mul] at h
  rw [h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  have he : 2*a + ((n-k:ℕ):ℝ) + s + ((k-s:ℕ):ℝ) - 1 = 2*a+n-1 := by
    rw [Nat.cast_sub hk, Nat.cast_sub hs']
    ring
  rw [row_beta a n k s hk hs', inner_beta ha (n-k) s (k-s), he,
      Nat.add_comm s (n-k), show k-s+(n-k) = n-s by omega]
  ring

end PhotonicLXEB.BetaCore

namespace PhotonicLXEB.BetaCore

theorem outer_beta {a : ℝ} (n k : ℕ) (hk : k ≤ n) :
    (∑ s ∈ Finset.range (k+1), ((k.choose s : ℂ) * (-1:ℂ)^s) *
        ((2*n-k).choose (n-s) : ℂ)⁻¹ / (P a (n-k+s) * P a (n-s))) =
      B a (n-k) k / ((2*n-k).factorial:ℂ) := by
  unfold B Collision.alt
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsk := Finset.mem_range.mp hs
  rw [Collision.chooseC (show n-s ≤ 2*n-k by omega), inv_div]
  dsimp only [mu]
  rw [show 2*n-k-(n-s) = n-k+s by omega, show n-k+(k-s) = n-s by omega]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end PhotonicLXEB.BetaCore

namespace PhotonicLXEB.BetaCore
open Collision
noncomputable section

/-- Both exponents are kept independent to expose the first-order recurrence. -/
def D (a : ℝ) (u v k : ℕ) : ℂ :=
  alt k (fun s t => mu a (u+s) * mu a (v+t))

lemma difference_D (a : ℝ) (u v k : ℕ) :
    D a u v (k+1) = D a u (v+1) k - D a (u+1) v k := by
  unfold D
  rw [step]
  unfold alt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  dsimp only
  rw [mul_sub,show v+(k-i+1) = v+1+(k-i) by omega,show u+(i+1) = u+1+i by omega]

lemma mu_step {a : ℝ} (ha : 0 < a) (u : ℕ) :
    ((a:ℂ) + u) * mu a (u+1) = ((u:ℂ)+1) * mu a u := by
  unfold mu
  have h : (a:ℂ) + u ≠ 0 := by exact_mod_cast (show a + (u:ℝ) ≠ 0 by positivity)
  have hu := p_ne ha u
  rw [p_step,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

lemma balance {a : ℝ} (ha : 0 < a) (u v k : ℕ) :
    ((a:ℂ)+u+k) * D a (u+1) v k + ((a:ℂ)+v+k) * D a u (v+1) k =
      ((u:ℂ)+v+k+2) * D a u v k := by
  induction k generalizing u v with
  | zero =>
    simp only [D,alt,Nat.zero_add,Finset.range_one,Finset.sum_singleton,
      Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,
      Nat.cast_zero,add_zero]
    linear_combination mu a v * mu_step ha u + mu a u * mu_step ha v
  | succ k ih =>
    rw [difference_D,difference_D,difference_D,Nat.cast_succ]
    have h := ih u (v+1)
    have g := ih (u+1) v
    simp only [Nat.cast_succ] at h g
    linear_combination h - g

theorem recurrence {a : ℝ} (ha : 0 < a) (N k : ℕ) :
    ((a:ℂ)+N+k) * ((a:ℂ)+N+k+1) * B a N (k+2) =
      (2*(N:ℂ)+k+3) * (2*(N:ℂ)+k+2) * B a N k -
      2 * ((a:ℂ)+N+k) * (2 * ((a:ℂ)+N+k) + 1) * B a (N+1) k := by
  change ((a:ℂ)+N+k) * ((a:ℂ)+N+k+1) * D a N N (k+1+1) =
      (2*(N:ℂ)+k+3) * (2*(N:ℂ)+k+2) * D a N N k -
      2 * ((a:ℂ)+N+k) * (2 * ((a:ℂ)+N+k) + 1) * D a (N+1) (N+1) k
  rw [difference_D,difference_D,difference_D]
  have h := balance ha (N+1) N k
  have g := balance ha N (N+1) k
  simp only [Nat.cast_succ] at h g
  linear_combination ((a:ℂ)+N+k) * h + ((a:ℂ)+N+k) * g +
    (2*(N:ℂ)+k+3) * balance ha N N k

end
end PhotonicLXEB.BetaCore

namespace PhotonicLXEB.BetaCore

theorem evaluate {a : ℝ} (ha : 0 < a) (N r : ℕ) : B a N (2*r) = rhs a N r := by
  induction r generalizing N with
  | zero =>
    simp [B, Collision.alt, mu, rhs, div_mul_div_comm]
  | succ r ih =>
    have hx : (a:ℂ) + N + ((2*r : ℕ):ℂ) ≠ 0 := by
      exact_mod_cast (show a + (N:ℝ) + 2*r ≠ 0 by positivity)
    have hx1 : (a:ℂ) + N + ((2*r : ℕ):ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show a + (N:ℝ) + 2*r + 1 ≠ 0 by positivity)
    have hy : (a:ℂ) + (N+r) ≠ 0 := by
      exact_mod_cast (show a + ((N:ℝ) + r) ≠ 0 by positivity)
    rw [Nat.mul_succ]
    apply mul_left_cancel₀ (mul_ne_zero hx hx1)
    rw [recurrence ha N (2*r), ih, ih]
    unfold rhs
    rw [show N+1+r = N+r+1 by omega, show N+1+2*r = N+2*r+1 by omega,
      show 2*r.succ = 2*r+1+1 by omega, show N+r.succ = N+r+1 by omega,
      show N+(2*r+1+1) = N+2*r+1+1 by omega]
    simp only [Nat.factorial_succ, p_step]
    push_cast at hx hx1 ⊢
    have hr : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hfac : (r.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
    have hPr := p_ne ha (N+r)
    have hP := p_ne ha (N+2*r)
    rw [add_assoc (a:ℂ) N] at hx hx1
    rw [← add_assoc (a:ℂ) ((N:ℂ)+2*r) 1]
    field_simp
    ring

end PhotonicLXEB.BetaCore

namespace PhotonicLXEB.BetaCore
open Collision

theorem scale {a : ℝ} (ha : 0 < a) (n r : ℕ) (hr : 2*r ≤ n) :
    (n.choose (2*r) : ℂ) * P a n * (rhs a (n-2*r) r / ((2*n-2*r).factorial:ℂ)) =
    ((n-r).choose r : ℂ) / ((2*n-2*r).choose n : ℂ) * (P (a-1) r / P a (n-r)) := by
  rw [chooseC hr, chooseC (show r ≤ n-r by omega),
      chooseC (show n ≤ 2*n-2*r by omega),rhs,
      show n-2*r+2*r = n by omega, show n-2*r+r = n-r by omega,
      show n-r-r = n-2*r by omega, show 2*n-2*r-n = n-2*r by omega]
  have hp := p_ne ha n
  have hp' := p_ne ha (n-r)
  have h₁ := fnz (2*r)
  have h₂ := fnz (n-2*r)
  have h₃ := fnz n
  have h₄ := fnz (2*n-2*r)
  have h₅ := fnz r
  field_simp

theorem weighted {a : ℝ} (ha : 0 < a) (n r : ℕ) (hr : 2*r ≤ n) :
    (∑ q ∈ Finset.range (n+1), ((swapCoeff n (2*r) q : ℚ) : ℂ) *
      ((1 / (n.choose q : ℂ)) * P a n / (P a q * P a (n-q)))) =
    (2 * (n:ℂ) - 4*r + 1) / (2 * (n:ℂ) - 2*r + 1) *
      (((n-r).choose r : ℂ) / ((2*n-2*r).choose n : ℂ)) *
      (P (2*a+n-1) (n-2*r) * P (a-1) r / P a (n-r)) := by
  rw [bridge ha n (2*r) hr,outer_beta n (2*r) hr,evaluate ha,Young.lead]
  calc
    _ = (2 * (n:ℂ) - 4*r + 1) / (2 * (n:ℂ) - 2*r + 1) * P (2*a+n-1) (n-2*r) *
        ((n.choose (2*r):ℂ) * P a n * (rhs a (n-2*r) r / ((2*n-2*r).factorial:ℂ))) := by
          push_cast
          ring
    _ = _ := by rw [scale ha n r hr]; ring

end PhotonicLXEB.BetaCore

open PhotonicLXEB

theorem lm2_standalone (m n r : ℕ) (hm : 1 ≤ m) (hr : r ≤ n / 2) :
    (youngProj m n (2 * r) * Dmn m n).trace =
      (((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
          ((Nat.choose (n - r) r : ℝ) / (Nat.choose (2 * n - 2 * r) n : ℝ)) *
          (poch ((m : ℝ) + n) (n - 2 * r) * poch (((m : ℝ) - 1) / 2) r /
            poch (((m : ℝ) + 1) / 2) (n - r)) : ℝ) : ℂ) := by
  have hk : 2*r ≤ n := by omega
  let a := ((m:ℝ)+1)/2
  have ha : 0 < a := by unfold a; positivity
  rw [Young.identified m n (2*r) hk, Young.pieces, Finset.sum_mul, Matrix.trace_sum]
  simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  refine Eq.trans (b := ∑ q ∈ Finset.range (n+1),
    ((swapCoeff n (2*r) q : ℚ) : ℂ) *
      ((1 / (n.choose q : ℂ)) * BetaCore.P a n / (BetaCore.P a q * BetaCore.P a (n-q)))) ?_ ?_
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [p9_trace m n q hm (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_natCast]
    rfl
  · rw [BetaCore.weighted ha n r hk]
    rw [show 2*a+n-1 = (m:ℝ)+n by unfold a; ring,show a-1 = ((m:ℝ)-1)/2 by unfold a; ring]
    simp only [BetaCore.P,a,Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]

end AverageReplay

section CollisionReplay
open Matrix ArgmaxDeFinetti.Supplement
namespace PhotonicLXEB
namespace Collision

variable {m n q : ℕ}

lemma binary_prod (v : Fin m → ℕ) (hv : ∀ j, v j ≤ 1) :
    (∏ j, (v j).factorial) = 1 := by
  refine Finset.prod_eq_one fun j _ => ?_
  have hj := hv j
  rcases show v j = 0 ∨ v j = 1 by omega with e | e <;> simp [e]

lemma binary_n0 (m n : ℕ) (j : Fin m) : n0occ m n j ≤ 1 := by
  unfold n0occ
  split <;> omega

lemma n0_mem (hnm : n ≤ m) : n0occ m n ∈ occPatterns m n := by
  apply Finset.Nat.mem_antidiagonalTuple.mpr
  simp only [n0occ, Finset.sum_boole, Nat.cast_id]
  calc
    _ = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n)) ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i _ j _ he; exact Fin.ext (congrArg (@Fin.val n) he)
      · intro j _
        exact ⟨Fin.castLE hnm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    _ = n := by simp

lemma partners (hq : q ≤ n) (i : Tup m n) (hi : occ i = n0occ m n) :
    ((Finset.univ.filter fun j : Tup m n => occ j = n0occ m n ∧
       occ (swapPrefix hq i) = occ (swapPrefix hq j)).card : ℝ) =
      (q.factorial : ℝ) * ((n-q).factorial : ℝ) := by
  let a := occ (i ∘ Fin.castLE hq)
  let b := occ (Multi.pieces m hq i).2
  have hsum : a+b = n0occ m n := by
    rw [← hi, Multi.total hq i, Multi.first hq i]
  have hsmall (j : Fin m) : a j + b j ≤ 1 := by
    change (a+b) j ≤ 1
    rw [hsum]
    exact binary_n0 m n j
  have ha := binary_prod a (fun j => (Nat.le_add_right _ _).trans (hsmall j))
  have hb := binary_prod b (fun j => (Nat.le_add_left _ _).trans (hsmall j))
  have hc := Multi.prefix_count hq a b (Resolve.occ_mem _) (Resolve.occ_mem _)
  rw [← Nat.cast_prod, ← Nat.cast_prod, ha, hb, Nat.cast_one, mul_one, mul_one, hsum] at hc
  rw [← hc]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => eq_comm

lemma pair_count (hnm : n ≤ m) (hq : q ≤ n) :
    ((Finset.univ : Finset (Tup m n × Tup m n)).filter
      (fun x => occ x.1 = n0occ m n ∧ occ x.2 = n0occ m n ∧
        occ (swapPrefix hq x.1) = occ (swapPrefix hq x.2))).card =
      n.factorial * (q.factorial * (n-q).factorial) := by
  have hs := Multi.count _ (n0_mem hnm)
  rw [← Nat.cast_prod, binary_prod _ (binary_n0 m n), Nat.cast_one, mul_one] at hs
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_mul, ← Finset.sum_boole, Fintype.sum_prod_type,
      ← hs, ← Finset.sum_boole, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : occ i = n0occ m n
  · simp only [hi, true_and, if_true, one_mul, Finset.sum_boole]
    exact partners hq i hi
  · simp [hi]

end Collision

theorem collision_swap {m n q : ℕ} (hnm : n ≤ m) (hq : q ≤ n) :
    Matrix.trace (bswap m n q * otimes (n0proj m n) (n0proj m n)) = ((n.choose q : ℂ)⁻¹) := by
  rw [n0proj, bswap_fock_trace hq, Collision.pair_count hnm hq,
      Collision.binary_prod _ (Collision.binary_n0 m n), Nat.cast_one, Nat.cast_mul, Nat.cast_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hc : (n.choose q : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
  have h : (n.choose q : ℂ) * q.factorial * (n-q).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hq
  field_simp
  linear_combination h

end PhotonicLXEB

namespace PhotonicLXEB.Young

private theorem row_total (n k s : ℕ) (hk : k ≤ n) (hs : s ≤ k) :
    (∑ q ∈ Finset.Icc s n,
        ((n.choose q : ℂ) * ((n-k).choose (q-s) : ℂ)) * (n.choose q : ℂ)⁻¹) =
      (2 : ℂ)^(n-k) := by
  calc
    _ = ∑ q ∈ Finset.Icc s n, ((n-k).choose (q-s) : ℂ) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hpos : 0 < n.choose q := Nat.choose_pos (Finset.mem_Icc.mp hq).2
      have hne : (n.choose q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [mul_comm (n.choose q : ℂ), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = ∑ q ∈ Finset.Icc s (n-k+s), ((n-k).choose (q-s) : ℂ) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro q hq
        simp only [Finset.mem_Icc] at hq ⊢
        omega
      · intro q hq hq'
        simp only [Finset.mem_Icc] at hq hq'
        rw [Nat.choose_eq_zero_of_lt (show n-k < q-s by omega), Nat.cast_zero]
    _ = ∑ i ∈ Finset.range (n-k+1), ((n-k).choose i : ℂ) := by
      symm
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
        rw [Nat.add_sub_cancel]
    _ = _ := by exact_mod_cast Nat.sum_range_choose (n-k)

theorem reduce10 (n k : ℕ) (hk : k ≤ n) :
    (∑ q ∈ Finset.range (n+1), ((swapCoeff n k q : ℚ) : ℂ) * (n.choose q : ℂ)⁻¹) =
      lead n k * (2:ℂ)^(n-k) * ∑ s ∈ Finset.range (k+1),
        ((k.choose s : ℂ) * (-1:ℂ)^s) * ((2*n-k).choose (n-s) : ℂ)⁻¹ := by
  have h := join_coeff n k hk (fun q => (n.choose q : ℂ)⁻¹)
  simp only [smul_eq_mul] at h
  rw [h, mul_assoc (lead n k)]
  apply congrArg (fun z => lead n k * z)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [row_total n k s hk (Nat.le_of_lt_succ (Finset.mem_range.mp hs))]
  ring

end PhotonicLXEB.Young

open PhotonicLXEB

theorem p10_standalone (m n r : ℕ) (hm : 1 ≤ m) (hnm : n ≤ m) (hr : r ≤ n / 2) :
    (youngProj m n (2 * r) * otimes (n0proj m n) (n0proj m n)).trace =
      (((2 : ℝ) ^ (n - 2 * r) * ((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1)) *
          ((Nat.choose n r : ℝ) / (Nat.choose (2 * n - 2 * r) (n - r) : ℝ)) : ℝ) : ℂ) := by
  clear hm
  have hk : 2*r ≤ n := by omega
  rw [Young.identified m n (2*r) hk, Young.pieces, Finset.sum_mul, Matrix.trace_sum]
  simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  refine Eq.trans (b := ∑ q ∈ Finset.range (n+1),
    ((swapCoeff n (2*r) q : ℚ) : ℂ) * (n.choose q : ℂ)⁻¹) ?_ ?_
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [collision_swap hnm (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
  · rw [Young.reduce10 n (2*r) hk, Young.lead, mul_right_comm _ ((n.choose (2*r) : ℂ)) ((2:ℂ)^(n-2*r)),
      mul_assoc _ (n.choose (2*r):ℂ), Collision.evaluation n r hk]
    push_cast
    ring

end CollisionReplay

open Matrix PhotonicLXEB

/- Partial-trace indexing from our accepted PhotonicLXEB.lemma_1
   (a2608a39-99a9-41f5-8ac1-103b398fb5cf), using the shared swap action
   and occupation counts from our Proposition 10 (7c0f9df6-fe82-4fe8-a0f2-d5192706c1de). -/
namespace PhotonicLXEB.SwapCount
open Matrix ArgmaxDeFinetti.Supplement
variable {m n q : ℕ}

private def front (hq : q ≤ n) (i : Tup m n) : Tup m q :=
  fun a => i (Fin.castLE hq a)

private def back (q : ℕ) (i : Tup m n) : Tup m (n-q) :=
  fun a => i ⟨q + a.val, by omega⟩

private lemma join_parts (hq : q ≤ n) (i : Tup m n) :
    joinIdx (N := n) (front hq i) (back q i) = i := by
  funext k
  simp only [joinIdx, front, back]
  split
  · rfl
  · congr 1
    exact Fin.ext (by simp only; omega)

private lemma front_join (hq : q ≤ n) (a : Tup m q) (u : Tup m (n-q)) :
    front hq (joinIdx (N := n) a u) = a := by
  funext k
  simp [front, joinIdx]

private lemma back_join (a : Tup m q) (u : Tup m (n-q)) :
    back q (joinIdx (N := n) a u) = u := by
  funext k
  simp [back, joinIdx, show ¬ q + k.val < q by omega]

/-- With marginal indices a,b and independent discarded indices u,v,
    the two columns of the trace summand are (b,u) and (a,v). -/
private def traceIndex (m : ℕ) (hq : q ≤ n) :
    (Tup m q × Tup m q × Tup m (n-q) × Tup m (n-q)) ≃ Tup m (2*n) where
  toFun w := glue (joinIdx w.2.1 w.2.2.1) (joinIdx w.1 w.2.2.2)
  invFun i := (front hq (sndHalf i), front hq (fstHalf i), back q (fstHalf i), back q (sndHalf i))
  left_inv w := by simp only [fst_glue, snd_glue, front_join, back_join]
  right_inv i := by simp only [join_parts, glue_halves]

private lemma mix_join (a b : Tup m q) (u v : Tup m (n-q)) :
    mix q (joinIdx (N := n) a u) (joinIdx b v) = joinIdx b u := by
  funext k
  by_cases h : k.val < q <;> simp [mix, joinIdx, h]

/-- The swap identity before restricting either operator to symmetric tensors. -/
theorem raw_marginal (hq : q ≤ n) (ρ σ : Op m n) :
    (swapProd m n q * otimes ρ σ).trace = (marginal q ρ * marginal q σ).trace := by
  let X := swapProd m n q * otimes ρ σ
  change (∑ i, X i i) = ∑ a, (marginal q ρ * marginal q σ) a a
  rw [← Equiv.sum_comp (traceIndex m hq) (fun i => X i i)]
  simp only [Fintype.sum_prod_type, traceIndex, Equiv.coe_fn_mk, X, swap_entry hq,
    mix_join, otimes, Matrix.of_apply, fst_glue, snd_glue]
  simp only [Matrix.mul_apply, marginal, Finset.sum_mul]
  simp only [Finset.mul_sum]

end PhotonicLXEB.SwapCount

namespace PhotonicLXEB.Young
open Matrix ArgmaxDeFinetti.Supplement
variable {m n q t : ℕ}

private def attachMode (m t : ℕ) : (Tup m t × Fin m) ≃ Tup m (t+1) where
  toFun z := Fin.cons z.2 z.1
  invFun u := (fun i => u i.succ, u 0)
  left_inv z := by simp
  right_inv u := by funext i; cases i using Fin.cases <;> simp

private lemma occ_attach (u : Tup m t) (r k : Fin m) :
    occ (attachMode m t (u,r)) k = occ u k + if r = k then 1 else 0 := by
  have hocc {j : ℕ} (a : Tup m j) : occ a k = ∑ i, if a i = k then (1:ℕ) else 0 := by
    simp [occ]
  rw [hocc, hocc, Fin.sum_univ_succ, Nat.add_comm]
  simp [attachMode]

private def mass (x : Fin m → ℕ) := ∏ k, (x k).factorial

private lemma mass_attach (x : Fin m → ℕ) (u : Tup m t) (r : Fin m) :
    mass (x + occ (attachMode m t (u,r))) =
      (x r + occ u r + 1) * mass (x + occ u) := by
  unfold mass
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((x + occ u) k).factorial) (Finset.mem_univ r)]
  simp only [Pi.add_apply, occ_attach, if_true, ← Nat.add_assoc, Nat.factorial_succ,
    ← Nat.mul_assoc]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k hk
  rw [if_neg (Finset.ne_of_mem_erase hk).symm, Nat.add_zero]

private lemma mass_sum_step (x : Fin m → ℕ) (hx : ∑ k, x k = q) (u : Tup m t) :
    (∑ r, mass (x + occ (attachMode m t (u,r)))) =
      (m + q + t) * mass (x + occ u) := by
  have hu : ∑ k, occ u k = t := Finset.Nat.mem_antidiagonalTuple.mp (Resolve.occ_mem u)
  simp_rw [mass_attach]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib, hx, hu]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  congr 1
  omega

private lemma mass_sum (hm : 1 ≤ m) (x : Fin m → ℕ) (hx : ∑ k, x k = q) (t : ℕ) :
    (∑ u : Tup m t, mass (x + occ u)) * (m+q-1).factorial =
      mass x * (m+q+t-1).factorial := by
  induction t with
  | zero =>
    have hz (u : Tup m 0) : occ u = 0 := by funext k; simp [occ]
    simp [hz]
  | succ t ih =>
    rw [← Equiv.sum_comp (attachMode m t) (fun u => mass (x + occ u)), Fintype.sum_prod_type]
    simp_rw [mass_sum_step x hx]
    rw [← Finset.mul_sum, Nat.mul_assoc, ih, show m+q+(t+1)-1 = (m+q+t-1)+1 by omega,
      Nat.factorial_succ, show m+q+t-1+1 = m+q+t by omega]
    ring

private lemma occ_join (hq : q ≤ n) (i : Tup m q) (u : Tup m (n-q)) :
    occ (joinIdx (N:=n) i u) = occ i + occ u := by
  have e : Multi.pieces m hq (joinIdx i u) = (i,u) := by
    apply Prod.ext
    · rw [Multi.first]
      funext k
      simp [joinIdx]
    · funext k
      change joinIdx (N:=n) i u ⟨q+k.val, by omega⟩ = u k
      simp [joinIdx]
  rw [Multi.total hq, e]


private lemma sym_dim_nonzero (hm : 1 ≤ m) (q : ℕ) :
    (Nat.choose (m+q-1) q : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.choose_pos (show q ≤ m+q-1 by omega)).ne'

private lemma mass_quotient (hm : 1 ≤ m) (hq : q ≤ n)
    (x : Fin m → ℕ) (hx : ∑ k, x k = q) :
    (∑ u : Tup m (n-q), (mass (x + occ u) : ℂ)) / (n.factorial:ℂ) =
      ((Nat.choose (m+n-1) n : ℂ) / (Nat.choose (m+q-1) q : ℂ)) *
        ((mass x : ℂ) / (q.factorial:ℂ)) := by
  have hf (j : ℕ) : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hd (j : ℕ) : (m+j-1).choose j * j.factorial * (m-1).factorial = (m+j-1).factorial := by
    have ht := Nat.choose_mul_factorial_mul_factorial (show j ≤ m+j-1 by omega)
    rwa [show m+j-1-j = m-1 by omega] at ht
  have hh := mass_sum hm x hx (n-q)
  rw [show m+q+(n-q)-1 = m+n-1 by omega, ← hd q, ← hd n] at hh
  rw [div_mul_div_comm, div_eq_div_iff (hf n) (mul_ne_zero (sym_dim_nonzero hm q) (hf q))]
  norm_cast
  apply mul_right_cancel₀ (Nat.factorial_ne_zero (m-1))
  rw [Nat.mul_assoc _ _ (m-1).factorial, hh]
  ring

theorem sym_marginal (hm : 1 ≤ m) (hq : q ≤ n) :
    marginal q (symProj m n) =
      ((Nat.choose (m+n-1) n : ℂ) / (Nat.choose (m+q-1) q : ℂ)) • symProj m q := by
  apply Matrix.ext
  intro i j
  simp only [marginal, Matrix.smul_apply, smul_eq_mul, Resolve.sym_entry, occ_join hq,
    add_left_inj]
  by_cases h : occ j = occ i
  · simp only [h, if_true, ← Nat.cast_prod, ← Finset.sum_div]
    exact mass_quotient hm hq (occ i) (Finset.Nat.mem_antidiagonalTuple.mp (Resolve.occ_mem i))
  · simp [h]

theorem sym_trace {m n : ℕ} (hm : 1 ≤ m) :
    (symProj m n).trace = (Nat.choose (m+n-1) n : ℂ) := by
  let a : Tup m 0 := fun k => Fin.elim0 k
  have he (u : Tup m n) : joinIdx (N:=n) a u = u := by
    funext k
    simp [joinIdx]
  calc
    _ = marginal 0 (symProj m n) a a := by
      change (∑ u : Tup m n, symProj m n u u) =
        ∑ u : Tup m n, symProj m n (joinIdx a u) (joinIdx a u)
      simp only [he]
    _ = _ := by
      rw [sym_marginal hm (Nat.zero_le n), Matrix.smul_apply, Resolve.sym_entry]
      simp [occ]

theorem swap_trace (hm : 1 ≤ m) (hq : q ≤ n) :
    (bswap m n q).trace = (Nat.choose (m+n-1) n : ℂ)^2 / (Nat.choose (m+q-1) q : ℂ) := by
  rw [bswap, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, tensor_idem,
    SwapCount.raw_marginal hq, sym_marginal hm hq, smul_mul_assoc, mul_smul_comm, sym_idem,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, sym_trace hm]
  have hn := sym_dim_nonzero hm q
  field_simp

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

private noncomputable def altDimSum (x h k : ℕ) : ℂ :=
  ∑ s ∈ Finset.range (k+1), (-1:ℂ)^s * (x.choose (k-s) : ℂ) * ((h+s).choose s : ℂ)

private theorem altDim_zero (x k : ℕ) :
    altDimSum x 0 (k+1) + altDimSum x 0 k = (x.choose (k+1) : ℂ) := by
  unfold altDimSum
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.choose_self, Nat.add_sub_add_right, Nat.sub_zero,
    Nat.cast_one, pow_succ, pow_zero, one_mul, mul_one, mul_neg_one, neg_mul,
    Finset.sum_neg_distrib]
  ring

private theorem altDim_next (x h k : ℕ) :
    altDimSum x (h+1) (k+1) + altDimSum x (h+1) k = altDimSum x h (k+1) := by
  unfold altDimSum
  rw [Finset.sum_range_succ', add_right_comm, ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.add_sub_add_right, pow_succ, ← Nat.add_assoc (h+1) s 1,
      Nat.choose_succ_succ, Nat.cast_add,
      show h + 1 + s = h + (s+1) by omega]
  ring

private theorem altDim_pascal (x k : ℕ) :
    ((x+1).choose (k+1) : ℂ) = (x.choose (k+1) : ℂ) + (x.choose k : ℂ) := by
  rw [Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- The signed binomial convolution for the dimension coefficient. -/
theorem alt_dimension (x h k : ℕ) (hx : h < x) :
    (∑ s ∈ Finset.range (k+1), (-1:ℂ)^s * (x.choose (k-s) : ℂ) *
      ((h+s).choose s : ℂ)) = ((x-h-1).choose k : ℂ) := by
  change altDimSum x h k = _
  induction k generalizing h with
  | zero => simp [altDimSum]
  | succ k ih =>
    induction h with
    | zero =>
      have e := altDim_zero x k
      rw [ih 0 hx] at e
      have hp := altDim_pascal (x-0-1) k
      rw [show x-0-1+1 = x by omega] at hp
      exact add_right_cancel (e.trans hp)
    | succ h jh =>
      have e := altDim_next x h k
      rw [ih (h+1) hx, jh (by omega)] at e
      have hp := altDim_pascal (x-(h+1)-1) k
      rw [show x-(h+1)-1+1 = x-h-1 by omega] at hp
      exact add_right_cancel (e.trans hp)

end PhotonicLXEB.Young

namespace PhotonicLXEB.Young

private lemma nests (x n q : ℕ) (hq : q ≤ n) :
    x.choose n * n.choose q = x.choose (n-q) * (x-(n-q)).choose q := by
  rw [← Nat.choose_symm hq, Nat.choose_mul (Nat.sub_le n q), Nat.sub_sub_self hq]

private lemma dim_row (m n k s : ℕ) (hm : 1 ≤ m) (hk : k ≤ n) (hs : s ≤ k) :
    (∑ q ∈ Finset.Icc s n, ((n.choose q : ℂ) * ((n-k).choose (q-s) : ℂ)) *
      (((m+n-1).choose n : ℂ)^2 / ((m+q-1).choose q : ℂ))) =
      ((m+n-1).choose n : ℂ) * ((m+(2*n-k)-1).choose (n-s) : ℂ) := by
  calc
    _ = ∑ q ∈ Finset.Icc s n, ((m+n-1).choose n : ℂ) *
          (((n-k).choose (q-s) : ℂ) * ((m+n-1).choose (n-q) : ℂ)) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := (Finset.mem_Icc.mp hq).2
      have d : ((m+q-1).choose q : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show q ≤ m+q-1 by omega)).ne'
      have e : ((m+n-1).choose n : ℂ) * (n.choose q : ℂ) =
          ((m+n-1).choose (n-q) : ℂ) * ((m+q-1).choose q : ℂ) := by
        exact_mod_cast (nests (m+n-1) n q hq').trans (by rw [show m+n-1-(n-q)=m+q-1 by omega])
      rw [← mul_div_assoc, div_eq_iff d]
      linear_combination ((m+n-1).choose n : ℂ) * ((n-k).choose (q-s) : ℂ) * e
    _ = ((m+n-1).choose n : ℂ) * ∑ t ∈ Finset.range (n-s+1),
          ((n-k).choose t : ℂ) * ((m+n-1).choose (n-s-t) : ℂ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun t _ => s+t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_range, Finset.mem_Icc] at ht ⊢
        omega
      · intro t _ u _ e
        exact Nat.add_left_cancel e
      · intro q hq
        simp only [Finset.mem_Icc] at hq
        exact ⟨q-s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t _
        rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]
    _ = _ := by
      congr 1
      have a := Nat.add_choose_eq (n-k) (m+n-1) (n-s)
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (n-k).choose i * (m+n-1).choose j), show n-k+(m+n-1)=m+(2*n-k)-1 by omega] at a
      exact_mod_cast a.symm

private lemma dim_term (m n k s : ℕ) (hm : 1 ≤ m) (hk : k ≤ n) (hs : s ≤ k) :
    (n.choose k : ℂ) * (k.choose s : ℂ) * ((m+n-1).choose n : ℂ) *
        ((m+(2*n-k)-1).choose (n-s) : ℂ) =
      ((2*n-k).choose (n-s) : ℂ) * ((m+(2*n-k)-1).choose (2*n-k) : ℂ) *
        ((m+n-1).choose (k-s) : ℂ) * ((n-k+s).choose s : ℂ) := by
  have a := nests n k s hs
  have b := Nat.choose_mul (n:=m+n-1) (k:=n) (s:=k-s) (by omega)
  have c := Nat.choose_mul (n:=m+(2*n-k)-1) (k:=2*n-k) (s:=n-s) (by omega)
  rw [show n-(k-s) = n-k+s by omega] at a b
  rw [show m+n-1-(k-s) = m+(n-k+s)-1 by omega] at b
  rw [show 2*n-k-(n-s) = n-k+s by omega, show m+(2*n-k)-1-(n-s) = m+(n-k+s)-1 by omega] at c
  norm_cast
  rw [a, mul_comm ((2*n-k).choose (n-s)), c]
  rw [mul_right_comm _ _ ((m+n-1).choose n), mul_comm (n.choose (k-s)),b]
  ring
end PhotonicLXEB.Young

namespace PhotonicLXEB.Young
open Matrix

/-- Evaluate the Young dimension from compressed permutations by two binomial convolutions. -/
theorem trace_dim (m n r : ℕ) (hm : 1 ≤ m) (hr : r ≤ n/2)
    (hswap : ∀ q ≤ n, (bswap m n q).trace =
        ((m+n-1).choose n : ℂ)^2 / ((m+q-1).choose q : ℂ)) :
    (youngProj m n (2*r)).trace =
      (((2*(n:ℝ)-4*r+1)/(2*(n:ℝ)-2*r+1) *
        (Nat.choose (m+(2*n-2*r)-1) (2*n-2*r) : ℝ) *
        (Nat.choose (m+2*r-2) (2*r) : ℝ) : ℝ) : ℂ) := by
  let k := 2*r
  have hk : k ≤ n := by unfold k; omega
  have h := join_coeff n k hk
    (fun q => ((m+n-1).choose n : ℂ)^2 / ((m+q-1).choose q : ℂ))
  simp only [smul_eq_mul] at h
  have H : (youngProj m n k).trace =
      ∑ q ∈ Finset.range (n+1), ((swapCoeff n k q : ℚ) : ℂ) *
        (((m+n-1).choose n : ℂ)^2 / ((m+q-1).choose q : ℂ)) := by
    rw [identified m n k hk, pieces, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Matrix.trace_smul, smul_eq_mul, hswap q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]
  have A : (∑ s ∈ Finset.range (k+1), (-1:ℂ)^s * ((m+n-1).choose (k-s) : ℂ) *
        ((n-k+s).choose s : ℂ)) = ((m+k-2).choose k : ℂ) := by
    by_cases e : k = 0
    · simp [e]
    · rw [alt_dimension (m+n-1) (n-k) k (by omega), show m+n-1-(n-k)-1=m+k-2 by omega]
  change (youngProj m n k).trace = _
  rw [H, h, lead]
  refine Eq.trans (b := (2*(n:ℂ)-2*k+1)/(2*(n:ℂ)-k+1) *
      ((m+(2*n-k)-1).choose (2*n-k) : ℂ) * ((m+k-2).choose k : ℂ)) ?_ ?_
  · rw [← A, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    rw [dim_row m n k s hm hk hs']
    have ne : ((2*n-k).choose (n-s) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show n-s ≤ 2*n-k by omega)).ne'
    have term := dim_term m n k s hm hk hs'
    let a : ℂ := (2*(n:ℂ)-2*k+1)/(2*(n:ℂ)-k+1)
    change a * _ * _ = a * _ * _
    calc
      _ = a * (-1:ℂ)^s * (((2*n-k).choose (n-s) : ℂ)⁻¹ *
          ((n.choose k : ℂ) * (k.choose s : ℂ) * ((m+n-1).choose n : ℂ) *
            ((m+(2*n-k)-1).choose (n-s) : ℂ))) := by ring
      _ = _ := by
        rw [term, ← mul_assoc _ _ ((n-k+s).choose s : ℂ)]
        field_simp
  · dsimp [k]
    push_cast
    ring

end PhotonicLXEB.Young

/- Scalar specialization of Kolarovszki, Kaposi, Zimborás and Oszmaniec,
   arXiv:2604.15258v2, Eqs. (33), (39), (B39), with Iris Ye's platform
   normalization. The Pochhammer step and binomial cast adapt our earlier
   proofs for PhotonicLXEB.lemma_2 (e57bb986-9189-4579-a14c-3e965156558c)
   and PhotonicLXEB.proposition_10 (7c0f9df6-fe82-4fe8-a0f2-d5192706c1de). -/
namespace PhotonicLXEB.Ratio3

private theorem pzero (x : ℝ) : poch x 0 = 1 := by simp [poch]

private theorem step (x : ℝ) (k : ℕ) : poch x (k+1) = poch x k * (x+k) := by
  simp [poch,ascPochhammer_succ_right,Polynomial.eval_mul,mul_comm,add_comm]

private theorem ppos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < poch x k := by
  induction k with
  | zero => rw [pzero]; norm_num
  | succ k ih => rw [step]; positivity

private theorem fact_pos (n : ℕ) : 0 < (n.factorial:ℝ) := by
  exact_mod_cast Nat.factorial_pos n

private theorem comb {a b : ℕ} (hb : b ≤ a) :
    (a.choose b : ℝ) = a.factorial / ((b.factorial : ℝ) * (a-b).factorial) := by
  apply (eq_div_iff (mul_ne_zero (fact_pos b).ne' (fact_pos _).ne')).mpr
  rw [← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb

private theorem pprod (x : ℝ) (a b : ℕ) :
    poch x (a+b) = poch x a * poch (x+a) b := by
  induction b with
  | zero => simp [pzero]
  | succ b ih =>
    rw [← Nat.add_assoc,step,ih,step (x+a)]
    push_cast
    ring

private theorem pfact (a b : ℕ) :
    poch ((a:ℝ)+1) b * (a.factorial:ℝ) = ((a+b).factorial:ℝ) := by
  induction b with
  | zero => simp [pzero]
  | succ b ih =>
    rw [step,← Nat.add_assoc,Nat.factorial_succ]
    push_cast
    rw [← ih]
    ring

theorem choose_rise (m k : ℕ) (hm : 1 ≤ m ∨ k = 0) :
    ((m+k-1).choose k : ℝ) = poch m k / (k.factorial:ℝ) := by
  rcases hm with hm|rfl
  · obtain ⟨a,rfl⟩ : ∃ a, m = a+1 := ⟨m-1,by omega⟩
    rw [show a+1+k-1 = a+k by omega,comb (show k ≤ a+k by omega),
      show a+k-k = a by omega,Nat.cast_add,Nat.cast_one,← pfact]
    have ha := fact_pos a
    have hk := fact_pos k
    field_simp
  · simp [pzero]

theorem duplicate (x : ℝ) (r : ℕ) :
    poch x (2*r) = (4:ℝ)^r * poch (x/2) r * poch ((x+1)/2) r := by
  induction r with
  | zero => simp [pzero]
  | succ r ih =>
    rw [Nat.mul_succ,step,step,ih,step (x/2),step ((x+1)/2),pow_succ]
    push_cast
    ring

private theorem arithmetic
    (a b l x A B C D E F G H I J K : ℝ)
    (hb : 0 < b) (hl : 0 < l) (hx : 0 < x) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) (hF : 0 < F) (hG : 0 < G)
    (hH : 0 < H) (hI : 0 < I) (hJ : 0 < J) (hK : 0 < K) :
    A / F * ((a * x * (F / (G * H) / l)) *
      (x * (H / (G * I) / (J / (F * I))) * (B * C / E)) /
      (x * (A * B / J) * (b * C * D / K))) =
    a * b * F * (x * (K / (G * G) / (b ^ 2 * l * D * E))) := by
  field_simp

theorem scalar (m n r : ℕ) (hm : 1 ≤ m) (hnm : n ≤ m) (hr : r ≤ n / 2) :
    (Nat.choose (m+n-1) n : ℝ) *
      (((2 : ℝ) ^ (n - 2 * r) * ((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1)) *
          ((Nat.choose n r : ℝ) / (Nat.choose (2 * n - 2 * r) (n - r) : ℝ))) *
       ((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
          ((Nat.choose (n - r) r : ℝ) / (Nat.choose (2 * n - 2 * r) n : ℝ)) *
          (poch ((m : ℝ) + n) (n - 2 * r) * poch (((m : ℝ) - 1) / 2) r /
            poch (((m : ℝ) + 1) / 2) (n - r))) /
       ((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
         (Nat.choose (m + (2*n-2*r) - 1) (2*n-2*r) : ℝ) *
         (Nat.choose (m + 2*r - 2) (2*r) : ℝ))) =
      (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
        ((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
            ((Nat.choose (2 * r) r : ℝ) /
              ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
                poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r)))) := by
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hc : 0 < poch (((m:ℝ)-1)/2) r := by
    by_cases h : m = 1
    · rw [show r = 0 by omega,pzero]
      norm_num
    · have h' : (1:ℝ) < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
      exact ppos (by linarith) _
  have hlead : 0 < (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) := by
    have h' : 2 * (r:ℝ) ≤ n := by exact_mod_cast (show 2*r ≤ n by omega)
    have hr0 : 0 ≤ (r:ℝ) := by positivity
    apply div_pos <;> linarith
  have h1 : poch m (2*n-2*r) = poch m n * poch ((m:ℝ)+n) (n-2*r) := by
    rw [show 2*n-2*r = n+(n-2*r) by omega,pprod]
  have h2 : ((m+2*r-2).choose (2*r) : ℝ) =
      4^r * poch (((m:ℝ)-1)/2) r * poch ((m:ℝ)/2) r / ((2*r).factorial:ℝ) := by
    rw [show m+2*r-2 = (m-1)+2*r-1 by omega,
      choose_rise (m-1) (2*r) (by omega),Nat.cast_sub hm,Nat.cast_one,duplicate,sub_add_cancel]
  have hpow : (2:ℝ)^n = 2^(n-2*r) * 4^r := by
    calc
      _ = (2:ℝ)^(n-2*r+2*r) := by rw [Nat.sub_add_cancel (show 2*r ≤ n by omega)]
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  have h16 : (16:ℝ)^r = ((4:ℝ)^r)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [choose_rise m n (Or.inl hm),choose_rise m (2*n-2*r) (Or.inl hm),h1,h2,
      comb (show r ≤ n by omega),comb (show r ≤ n-r by omega),
      comb (show n ≤ 2*n-2*r by omega),comb (show r ≤ 2*r by omega),
      show n-r-r = n-2*r by omega,show 2*n-2*r-n = n-2*r by omega,
      show 2*r-r = r by omega,hpow,h16]
  apply arithmetic
  · positivity
  · exact_mod_cast Nat.choose_pos (show n-r ≤ 2*n-2*r by omega)
  · exact hlead
  · exact ppos hm0 _
  · exact ppos (by positivity) _
  · exact hc
  · exact ppos (by positivity) _
  · exact ppos (by positivity) _
  all_goals exact fact_pos _

end PhotonicLXEB.Ratio3

namespace PLimit
open Matrix PhotonicLXEB
open scoped ComplexOrder

private lemma n0_mem (m n : ℕ) (hnm : n ≤ m) : n0occ m n ∈ occPatterns m n := by
  apply Finset.Nat.mem_antidiagonalTuple.mpr
  unfold n0occ
  simp only [Finset.sum_boole, Nat.cast_id]
  have e : (Finset.univ.filter fun i : Fin m => i.val < n) =
      Finset.univ.image (fun j : Fin n => Fin.castLE hnm j) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨i.val,h⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [e, Finset.card_image_of_injective _ (by intro i j hij; exact Fin.ext (congrArg (fun a : Fin m => a.val) hij)),
    Finset.card_univ, Fintype.card_fin]

private theorem fock_trace {m n : ℕ} (v : Fin m → ℕ) (hv : v ∈ occPatterns m n) :
    Matrix.trace (fockProj (n:=n) v) = 1 := by
  have hc : (((Finset.univ.filter fun i : Tup m n => occ i = v).card : ℕ) : ℂ) *
       ((∏ k, (v k).factorial : ℕ) : ℂ) = (n.factorial:ℂ) := by
    simpa using congrArg Complex.ofReal (Multi.count v hv)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, SwapCount.fock_entry, and_self]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, SwapCount.mass,
      ← mul_div_assoc, hc, div_self (by exact_mod_cast Nat.factorial_ne_zero n)]

theorem input (m n : ℕ) (hnm : n ≤ m) : IsSymState (n0proj m n) := by
  unfold n0proj
  exact ⟨⟨Matrix.posSemidef_vecMulVec_self_star _, fock_trace _ (n0_mem m n hnm)⟩,
      (SwapCount.sym_fock _).1⟩
end PLimit

namespace PLimit

theorem occ_card (m n : ℕ) : (occPatterns m n).card = Nat.choose (n + m - 1) n := by
  let e : ↥(occPatterns m n) ≃ {v : Fin m → ℕ // ∑ i, v i = n} :=
    ⟨fun v => ⟨v.1, Finset.Nat.mem_antidiagonalTuple.mp v.2⟩,
     fun v => ⟨v.1, Finset.Nat.mem_antidiagonalTuple.mpr v.2⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.card_coe,
      Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype (Fin m) n).symm),
      Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm m n]

end PLimit

theorem full_dimension (m n : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r ≤ n/2) :
    (youngProj m n (2*r)).trace =
      (((2*(n:ℝ)-4*r+1)/(2*(n:ℝ)-2*r+1) *
        (Nat.choose (m+(2*n-2*r)-1) (2*n-2*r) : ℝ) *
        (Nat.choose (m+2*r-2) (2*r) : ℝ) : ℝ) : ℂ) :=
  Young.trace_dim m n r hm hr (fun _ hq => Young.swap_trace hm hq)

open MeasureTheory Matrix
namespace PhotonicLXEB.Ratio3

private theorem patterns (m n : ℕ) (Y : Op m (2*n)) (hc : (occPatterns m n).card ≠ 0) :
    (∑ v ∈ occPatterns m n, (Y * otimes (fockProj (n := n) v) (fockProj (n := n) v)).trace) =
    ((occPatterns m n).card : ℂ) * (Y * Dmn m n).trace := by
  have h : ((occPatterns m n).card : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [Dmn, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_inv_cancel_left₀ h,
    Finset.mul_sum, Matrix.trace_sum]

private theorem reorder (a b d : ℝ) (c : ℕ) :
    (a:ℂ) / (d:ℂ) * ((c:ℂ) * (b:ℂ)) = (((c:ℝ) * (a * b / d) : ℝ) : ℂ) := by
  push_cast
  ring

theorem assemble (m n : ℕ) (hm : 1 ≤ m) (hnm : n ≤ m)
    (hp1 : ∀ (ρ : Op m n), IsSymState ρ → ∀ v ∈ occPatterns m n,
      ((∫ U, (outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v) ^ 2
        ∂QAdvFew.PoQOracle.Supplement.haarU (Fin m) : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        (youngProj m n (2 * r) * otimes ρ ρ).trace / (youngProj m n (2 * r)).trace *
          (youngProj m n (2 * r) * otimes (fockProj (n := n) v) (fockProj (n := n) v)).trace)
    (hp10 : ∀ r : ℕ, r ≤ n / 2 →
      (youngProj m n (2 * r) * otimes (n0proj m n) (n0proj m n)).trace =
      (((2 : ℝ) ^ (n - 2 * r) * ((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1)) *
          ((Nat.choose n r : ℝ) / (Nat.choose (2 * n - 2 * r) (n - r) : ℝ)) : ℝ) : ℂ))
    (hl2 : ∀ r : ℕ, r ≤ n / 2 →
      (youngProj m n (2 * r) * Dmn m n).trace =
      (((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
          ((Nat.choose (n - r) r : ℝ) / (Nat.choose (2 * n - 2 * r) n : ℝ)) *
          (poch ((m : ℝ) + n) (n - 2 * r) * poch (((m : ℝ) - 1) / 2) r /
            poch (((m : ℝ) + 1) / 2) (n - r)) : ℝ) : ℂ))
    (hs : IsSymState (n0proj m n))
    (hc : (occPatterns m n).card = Nat.choose (m+n-1) n)
    (hd : ∀ r : ℕ, r ≤ n / 2 →
      (youngProj m n (2*r)).trace =
      (((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
          (Nat.choose (m + (2*n-2*r) - 1) (2*n-2*r) : ℝ) *
          (Nat.choose (m + 2*r - 2) (2*r) : ℝ) : ℝ) : ℂ)) :
    lxeRef (n0proj m n) =
      (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
        ∑ r ∈ Finset.range (n / 2 + 1),
          (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
            ((Nat.choose (2 * r) r : ℝ) /
              ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
                poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r))) := by
  have hc0 : (occPatterns m n).card ≠ 0 := by
    rw [hc]
    exact (Nat.choose_pos (by omega)).ne'
  apply Complex.ofReal_injective
  calc
    _ = ∑ v ∈ occPatterns m n, ∑ r ∈ Finset.range (n / 2 + 1),
        (youngProj m n (2 * r) * otimes (n0proj m n) (n0proj m n)).trace /
          (youngProj m n (2 * r)).trace *
          (youngProj m n (2 * r) * otimes (fockProj (n := n) v) (fockProj (n := n) v)).trace := by
      rw [lxeRef, Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun v hv => hp1 _ hs v hv)
    _ = _ := by
      conv_rhs => rw [Finset.mul_sum, Complex.ofReal_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      rw [← Finset.mul_sum, patterns m n _ hc0, hc, hp10 r hr', hl2 r hr', hd r hr',
        reorder, scalar m n r hm hnm hr']

end PhotonicLXEB.Ratio3

theorem p3_standalone (m n : ℕ) (hm : 1 ≤ m) (hnm : n ≤ m) :
    lxeRef (n0proj m n) =
      (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
        ∑ r ∈ Finset.range (n / 2 + 1),
          (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
            ((Nat.choose (2 * r) r : ℝ) /
              ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
                poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r))) := by
  have hc : (occPatterns m n).card = Nat.choose (m+n-1) n := by
    rw [PLimit.occ_card, Nat.add_comm n m]
  exact Ratio3.assemble m n hm hnm (p1_standalone m n hm)
    (fun r hr => p10_standalone m n r hm hnm hr)
    (fun r hr => lm2_standalone m n r hm hr) (PLimit.input m n hnm) hc
    (full_dimension m n hm)

/- The next inequality follows from our finite-sum telescoping proof
   in the Lemma 5 work. The two-copy evaluation above discharges the
   premise of the closed-form-to-experiment implication. -/
noncomputable section
open Filter Topology PhotonicLXEB

namespace PLimit

def term (m n r : ℕ) : ℝ :=
  (Nat.choose (n + m - 1) n : ℝ) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) *
    ((Nat.choose (2 * r) r : ℝ) /
      ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
       poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r)))

def weight (n r : ℕ) : ℝ :=
  (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1)

end PLimit

namespace PLimit

private lemma poch_step (x : ℝ) (k : ℕ) :
    poch x (k + 1) = poch x k * (x + k) := ascPochhammer_succ_eval k x

private lemma binom_step (k : ℕ) :
    (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) / (k + 1 : ℝ) := by
  apply (eq_div_iff (by positivity : (k + 1 : ℝ) ≠ 0)).2
  rw [mul_comm]
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

theorem term_pos {m n r : ℕ} (hm : 1 ≤ m) (hr : 2*r ≤ n) : 0 < term m n r := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1 := Nat.choose_pos (show n ≤ n + m - 1 by omega)
  have h2 := Nat.choose_pos (show r ≤ 2 * r by omega)
  have h3 := Nat.choose_pos (show n - r ≤ 2 * n - 2 * r by omega)
  have h4 : 0 < poch ((m : ℝ) / 2) r := ascPochhammer_pos _ _ (by positivity)
  have h5 : 0 < poch (((m : ℝ) + 1) / 2) (n-r) := ascPochhammer_pos _ _ (by positivity)
  unfold term
  positivity

/-- The ratio is written without division, so it also transports across
the central index without additional cancellation arguments. -/
theorem ratio {m n r : ℕ} (hm : 1 ≤ m) (hr : 2*(r+1) ≤ n) :
    let A := 2 * ((r+1:ℕ):ℝ)
    let B := 2 * (n:ℝ) - 2 * ((r+1:ℕ):ℝ) + 1
    term m n r * (A-1) * B * ((m:ℝ) + B) =
      term m n (r+1) * A * (B+1) * ((m:ℝ) + A - 2) := by
  let s := n - (r + 1)
  have ns : n - r = s + 1 := by unfold s; omega
  have cs : 2 * n - 2 * r = 2 * (s + 1) := by omega
  have csp : 2 * n - 2 * (r + 1) = 2 * s := by unfold s; omega
  have hB : 2 * (n : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + 1 = 2 * (s : ℝ) + 1 := by
    unfold s
    rw [Nat.cast_sub (by omega)]
    ring
  dsimp only
  rw [hB]
  unfold term
  rw [cs, ns, csp, show n - (r+1) = s from rfl]
  rw [binom_step s, binom_step r, poch_step, poch_step, pow_succ]
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc := Nat.choose_pos (show s ≤ 2 * s by omega)
  have hp : 0 < poch ((m : ℝ) / 2) r := ascPochhammer_pos _ _ (by positivity)
  have hq : 0 < poch (((m : ℝ) + 1) / 2) s := ascPochhammer_pos _ _ (by positivity)
  push_cast
  field_simp
  ring

end PLimit

namespace PLimit

-- The two binomial recurrences specialize our earlier PhotonicFormal argument.
private theorem bd_up (a b : ℕ) :
    ((a+b).choose a : ℝ) * (a+b+1 : ℝ) = ((a+(b+1)).choose a : ℝ) * (b+1:ℝ) := by
  have t := Nat.choose_mul_succ_eq (a+b) a
  rw [show a+b+1-a=b+1 by omega, Nat.add_assoc] at t
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_assoc] using
    congrArg (fun n : ℕ => (n:ℝ)) t

private theorem bd_right (a b : ℕ) :
    ((a+b).choose a : ℝ) * (a+b+1 : ℝ) = (((a+1)+b).choose (a+1) : ℝ) * (a+1:ℝ) := by
  rw [Nat.choose_symm_add, Nat.choose_symm_add (a:=a+1) (b:=b),
    Nat.add_comm a b, Nat.add_comm (a+1) b, add_comm (a:ℝ) b]
  exact bd_up b a

private theorem bd_central (r : ℕ) :
    ((2*(r+1)).choose (r+1) : ℝ) =
    2 * ((2*r).choose r : ℝ) * (2*r+1 : ℝ) / ((r:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (r:ℝ)+1 ≠ 0)).mpr
  have a := bd_up r r
  have b := bd_right r (r+1)
  rw [show r + r = 2*r by omega] at a
  rw [show r+1+(r+1)=2*(r+1) by omega,Nat.cast_add,Nat.cast_one] at b
  linear_combination -2*a - b

private theorem bd_succ (a : ℝ) (r : ℕ) : poch a (r+1) = poch a r * (a+r) := by
  simp [poch,ascPochhammer_succ_right]

private theorem bd_pos {a : ℝ} (h : 0 < a) (r : ℕ) : 0 < poch a r := by
  induction r with
  | zero => simp [poch]
  | succ r ih => rw [bd_succ]; positivity

private def bd_lead (m n : ℕ) : ℝ :=
  (Nat.choose (n+m-1) n : ℝ) * ((2:ℝ)^n * (Nat.factorial n : ℝ))

private theorem bd_step {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    bd_lead m (n+1) = 2 * ((m:ℝ)+n) * bd_lead m n := by
  have h := bd_right n (m-1)
  rw [Nat.cast_sub hm, Nat.cast_one] at h
  unfold bd_lead
  rw [show n+1+m-1=n+1+(m-1) by omega, show n+m-1=n+(m-1) by omega,
      pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  linear_combination -2 * (2:ℝ)^n * (n.factorial:ℝ) * h

theorem central_duplication {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (Nat.choose (2*r+m-1) (2*r) : ℝ) * ((2:ℝ)^(2*r) * (Nat.factorial (2*r) : ℝ)) =
    (16:ℝ)^r * poch ((m:ℝ)/2) r * poch (((m:ℝ)+1)/2) r := by
  change bd_lead m (2*r) = _
  induction r with
  | zero => simp [bd_lead, poch]
  | succ r ih =>
    rw [show 2*(r+1)=2*r+1+1 by omega, bd_step hm, bd_step hm, ih, pow_succ, bd_succ, bd_succ]
    push_cast
    ring

theorem even_term {m : ℕ} (hm : 1 ≤ m) (r : ℕ) : term m (2*r) r = 1 := by
  have hu := bd_pos (show 0 < (m:ℝ)/2 by positivity) r
  have hv := bd_pos (show 0 < ((m:ℝ)+1)/2 by positivity) r
  have hc : 0 < ((2*r).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [term, central_duplication hm, show 2*(2*r)-2*r=2*r by omega, show 2*r-r=r by omega]
  field_simp

theorem odd_term {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    term m (2*r+1) r * (2*(r:ℝ)+1) * ((m:ℝ)+2*r+1) = (2*(r:ℝ)+2)*((m:ℝ)+2*r) := by
  have hu := bd_pos (show 0 < (m:ℝ)/2 by positivity) r
  have hv := bd_pos (show 0 < ((m:ℝ)+1)/2 by positivity) r
  have hc : 0 < ((2*r).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h := bd_step hm (2*r)
  unfold bd_lead at h
  rw [term, h, central_duplication hm, show 2*(2*r+1)-2*r=2*(r+1) by omega,
    show 2*r+1-r=r+1 by omega, bd_central, bd_succ]
  push_cast
  rw [show ((m:ℝ)+1)/2+r=((m:ℝ)+2*r+1)/2 by ring]
  field_simp

theorem boundary {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    term m n (n/2) * (2 * ((n/2 : ℕ):ℝ) + 1) *
      ((m : ℝ) + (2 * (n : ℝ) - 2 * ((n/2 : ℕ):ℝ) + 1) - 2) =
        ((n:ℝ)+1) * ((m:ℝ)+n-1) := by
  let r := n/2
  rcases show n=2*r ∨ n=2*r+1 by unfold r; omega with hn|hn
  · rw [hn,show 2*r/2=r by omega,even_term hm]
    push_cast
    ring
  · rw [hn,show (2*r+1)/2=r by omega]
    push_cast
    linear_combination odd_term hm r

end PLimit

namespace PLimit

def gap (n r : ℕ) : ℝ := (n:ℝ) - 2 * r
def sqgap (n r : ℕ) : ℝ := gap n r * (gap n r + 1)
def cap (m n : ℕ) : ℝ := (n:ℝ)^2 + 3*n + m - 1
def scale (m n : ℕ) : ℝ := (m:ℝ) + 2*n
def T (m n r : ℕ) : ℝ := weight n r * term m n r
def Q (m n : ℕ) : ℕ → ℝ
  | 0 => 0
  | r+1 => term m n r * (2 * (r:ℝ) + 1) * ((m : ℝ) + (2 * (n : ℝ) - 2 * r + 1) - 2)
def delta (m n r : ℕ) : ℝ := Q m n (r+1) - Q m n r

end PLimit

namespace PLimit

/-- The backward term in the discrete difference vanishes at the
left endpoint. At all later indices it is fixed by the term ratio. -/
private theorem prev_mul {m n r : ℕ} (hm : 1 ≤ m) (hr : 2*r ≤ n) :
    let A := 2 * (r : ℝ)
    let B := 2 * (n : ℝ) - 2 * r + 1
    Q m n r * B = term m n r * A * (B+1) * ((m : ℝ) + A - 2) := by
  cases r with
  | zero => simp [Q]
  | succ r =>
    have h := ratio hm hr
    dsimp only at h ⊢
    rw [← h, Q]
    push_cast
    ring

/-- The factor relating a summand to its discrete difference is the
same quadratic polynomial at both endpoints and in the interior. -/
theorem point {m n r : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 2*r ≤ n) :
    0 ≤ T m n r ∧ 0 ≤ Q m n (r+1) ∧
    delta m n r = (cap m n - sqgap n r) * T m n r ∧
    (n:ℝ) ≤ cap m n - sqgap n r ∧
    (2 * gap n r + 1) * Q m n (r+1) ≤ 2 * scale m n * delta m n r := by
  let A := 2 * (r : ℝ)
  let B := 2 * (n : ℝ) - 2 * r + 1
  have mh : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have nh : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have rh : 2 * (r : ℝ) ≤ n := by exact_mod_cast hr
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : (n : ℝ) + 1 ≤ B := by unfold B; linarith
  have hbp : 0 < B := by linarith
  have hmb : 0 ≤ (m : ℝ) + B - 2 := by linarith
  have hscale : (m : ℝ) + B - 2 ≤ scale m n := by
    unfold scale B
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hterm := term_pos hm hr
  have hgap : 0 ≤ gap n r := sub_nonneg.mpr rh
  have hw : T m n r * B = (2 * gap n r + 1) * term m n r := by
    change (2 * (n : ℝ) - 4 * r + 1) / B * term m n r * B = _
    rw [mul_right_comm, div_mul_cancel₀ _ hbp.ne']
    unfold gap
    ring
  have ht : 0 ≤ T m n r := by
    apply nonneg_of_mul_nonneg_left _ hbp
    rw [hw]
    positivity
  have hq : Q m n (r+1) = term m n r * (A+1) * ((m:ℝ) + B - 2) := by
    rw [Q]
  have hd : delta m n r = (cap m n - sqgap n r) * T m n r := by
    have hprev : Q m n r * B = term m n r * A * (B+1) * ((m:ℝ) + A - 2) :=
      prev_mul hm hr
    apply mul_right_cancel₀ hbp.ne'
    rw [delta, sub_mul, hprev, hq, mul_assoc _ (T m n r) B, hw]
    unfold cap sqgap gap A B
    ring
  have hpoly : cap m n - sqgap n r = (A+1)*B + (m : ℝ) - 2 + A := by
    unfold cap sqgap gap A B
    ring
  have hbnd : B ≤ (A+1)*B := by nlinarith only [mul_nonneg ha hbp.le]
  have hcap : (n : ℝ) ≤ cap m n - sqgap n r := by rw [hpoly]; linarith
  have hc : (A+1)*B ≤ 2*(cap m n - sqgap n r) := by rw [hpoly]; linarith
  refine ⟨ht, hq.symm ▸ ?_, hd, hcap, ?_⟩
  · positivity
  · calc
      _ = (A+1)*B * ((m:ℝ) + B - 2) * T m n r := by
        rw [hq]
        calc
          _ = ((2 * gap n r + 1) * term m n r) * (A+1) * ((m:ℝ) + B - 2) := by ring
          _ = _ := by rw [← hw]; ring
      _ ≤ (2 * (cap m n - sqgap n r)) * scale m n * T m n r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hc hscale hmb (by linarith)) ht
      _ = _ := by rw [hd]; ring

end PLimit

namespace PLimit
open Finset

lemma gap_nn {n r : ℕ} (h : 2*r ≤ n) : 0 ≤ gap n r := by
  have ht : 2 * (r:ℝ) ≤ n := by exact_mod_cast h
  exact sub_nonneg.mpr ht

lemma sqgap_nn {n r : ℕ} (h : 2*r ≤ n) : 0 ≤ sqgap n r := by
  unfold sqgap
  have := gap_nn h
  positivity

lemma diff_sqgap (n r : ℕ) :
    sqgap n r - sqgap n (r+1) ≤ 2 * (2 * gap n r + 1) := by
  unfold sqgap gap
  push_cast
  linarith

lemma diff_power {n r : ℕ} (h : 2*r ≤ n) :
    sqgap n r ^ 2 - sqgap n (r+1) ^ 2 ≤ 4 * (2 * gap n r + 1) * sqgap n r := by
  have h₁ := mul_le_mul_of_nonneg_right (diff_sqgap n r) (sqgap_nn h)
  linarith only [h₁, sq_nonneg (sqgap n r - sqgap n (r+1))]

lemma last_sqgap (n : ℕ) :
    sqgap n (n/2+1) = 2 ∨ sqgap n (n/2+1) = 0 := by
  have h : n = 2 * (n/2) ∨ n = 2 * (n/2) + 1 := by omega
  unfold sqgap gap
  push_cast
  rcases h with h|h
  · have hn : (n:ℝ) = 2 * ((n/2 : ℕ):ℝ) := by exact_mod_cast h
    left
    rw [hn]
    ring
  · have hn : (n:ℝ) = 2 * ((n/2 : ℕ):ℝ) + 1 := by exact_mod_cast h
    right
    rw [hn]
    ring

lemma telescope (m n : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (n/2+1), f r * delta m n r =
      f (n/2+1) * Q m n (n/2+1) +
      ∑ r ∈ range (n/2+1), (f r - f (r+1)) * Q m n (r+1) := by
  have h := Finset.sum_range_sub (fun i => f i * Q m n i) (n/2+1)
  rw [show Q m n 0 = 0 from rfl, mul_zero, sub_zero] at h
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold delta
  ring

/-- Two summations by parts control the contribution of small indices
without a split into a central region and tails. -/
theorem moments (m n : ℕ)
    (h : ∀ r, 2 * r ≤ n → 0 ≤ Q m n (r+1) ∧
      (2 * gap n r + 1) * Q m n (r+1) ≤ 2 * scale m n * delta m n r) :
    let b := Q m n (n/2+1)
    let M := scale m n
    (∑ r ∈ range (n/2+1), sqgap n r * delta m n r) ≤ (2 + 4*M) * b ∧
    (∑ r ∈ range (n/2+1), sqgap n r ^ 2 * delta m n r) ≤
      (4 + 8*M*(2+4*M)) * b := by
  intro b M
  have hb : 0 ≤ b := (h (n/2) (by omega)).1
  have hm : 0 ≤ M := by unfold M scale; positivity
  have hd : ∑ r ∈ range (n/2+1), delta m n r = b := by
    rw [show b = Q m n (n/2+1) from rfl]
    unfold delta
    rw [Finset.sum_range_sub]
    simp [Q]
  have hlast : sqgap n (n/2+1) * b ≤ 2*b ∧ sqgap n (n/2+1)^2 * b ≤ 4*b := by
    rcases last_sqgap n with h|h <;> rw [h] <;> constructor <;> linarith
  have hfirst : (∑ r ∈ range (n/2+1), sqgap n r * delta m n r) ≤ (2 + 4*M) * b := by
    rw [telescope, add_mul]
    refine add_le_add hlast.1 ?_
    rw [show 4*M*b = ∑ r ∈ range (n/2+1), 4*M*delta m n r from
      (by rw [← Finset.mul_sum, hd])]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : 2 * r ≤ n := by rw [mem_range] at hr; omega
    obtain ⟨ha,hb'⟩ := h r hr'
    change (2 * gap n r + 1) * Q m n (r+1) ≤ 2 * M * delta m n r at hb'
    linarith only [hb', mul_le_mul_of_nonneg_right (diff_sqgap n r) ha]
  refine ⟨hfirst, ?_⟩
  rw [telescope m n (fun r => sqgap n r ^ 2), add_mul, mul_assoc (8*M)]
  refine add_le_add hlast.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hfirst (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr' : 2 * r ≤ n := by rw [mem_range] at hr; omega
  obtain ⟨ha,hb'⟩ := h r hr'
  change (2 * gap n r + 1) * Q m n (r+1) ≤ 2 * M * delta m n r at hb'
  linarith only [mul_le_mul_of_nonneg_right hb' (sqgap_nn hr'),
    mul_le_mul_of_nonneg_right (diff_power hr') ha]

end PLimit

namespace PLimit
open Finset

theorem total (m n : ℕ) : acClosedBS m n = ∑ r ∈ range (n/2+1), T m n r := by
  unfold acClosedBS lxeClosedBS
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold T term weight
  ring

/-- For X = j(j+1) we have C T = ΔQ + X T. Expand just once more,
then use n T ≤ ΔQ in the remainder. -/
lemma one_step {C X d n t : ℝ} (h : d = (C-X)*t) (hw : n ≤ C-X) (ht : 0 ≤ t) :
    n * C * (X * t) ≤ n * (X * d) + X^2 * d := by
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw ht) (sq_nonneg X)
  rw [h]
  linarith only [hs]

theorem estimate (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let C : ℝ := (n:ℝ)^2 + 3*n + m - 1
    let b : ℝ := ((n:ℝ)+1)*((m:ℝ)+n-1)
    let M : ℝ := (m:ℝ)+2*n
    0 ≤ C * acClosedBS m n - b ∧
    (n:ℝ) * C * (C * acClosedBS m n - b) ≤
      ((n:ℝ) * (2 + 4*M) + (4 + 8*M*(2+4*M))) * b := by
  intro C b M
  have hend : Q m n (n/2+1) = b := boundary hm n
  have hsum : ∑ r ∈ range (n/2+1), delta m n r = b := by
    unfold delta
    rw [Finset.sum_range_sub, hend, show Q m n 0 = 0 from rfl, sub_zero]
  have hdiff : C * acClosedBS m n - b =
      ∑ r ∈ range (n/2+1), sqgap n r * T m n r := by
    rw [total, Finset.mul_sum, ← hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : 2 * r ≤ n := by rw [Finset.mem_range] at hr; omega
    rw [(point hm hn hr').2.2.1]
    change cap m n * _ - _ = _
    ring
  rw [hdiff]
  constructor
  · refine Finset.sum_nonneg fun r hr => ?_
    have hr' : 2 * r ≤ n := by rw [Finset.mem_range] at hr; omega
    exact mul_nonneg (sqgap_nn hr') (point hm hn hr').1
  · obtain ⟨h₁,h₂⟩ := moments m n (fun r hr => ⟨(point hm hn hr).2.1,
      (point hm hn hr).2.2.2.2⟩)
    rw [hend] at h₁ h₂
    calc
      _ ≤ (n:ℝ) * (∑ r ∈ range (n/2+1), sqgap n r * delta m n r) +
          ∑ r ∈ range (n/2+1), sqgap n r ^ 2 * delta m n r := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' : 2 * r ≤ n := by rw [Finset.mem_range] at hr; omega
            obtain ⟨ht,_,hd,hw,_⟩ := point hm hn hr'
            exact one_step hd hw ht
      _ ≤ _ := by
            rw [add_mul, mul_assoc (n:ℝ)]
            exact add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)) h₂

end PLimit

namespace PLimit
open Finset

/-- A second telescoping sequence vanishes at both ends. -/
def R (m n : ℕ) : ℕ → ℝ
  | 0 => 0
  | r+1 => term m n r * (2 * (r:ℝ) + 1) * gap n r * (gap n r - 1)

def upperCoeff (m n : ℕ) : ℝ := (n:ℝ)^2 + 5*n + 3*m - 3

theorem last_R (m n : ℕ) : R m n (n/2+1) = 0 := by
  have hg : gap n (n/2) = 0 ∨ gap n (n/2) = 1 := by
    rcases (show n = 2 * (n/2) ∨ n = 2 * (n/2) + 1 by omega) with h|h
    · have hh : (n:ℝ) = 2 * ((n/2:ℕ):ℝ) := by exact_mod_cast h
      left
      unfold gap
      linarith
    · have hh : (n:ℝ) = 2 * ((n/2:ℕ):ℝ) + 1 := by exact_mod_cast h
      right
      unfold gap
      linarith
  rcases hg with h|h <;> simp [R, h]

private lemma prev_bound {m n r : ℕ} (hm : 1 ≤ m) (hr : 2*r ≤ n) :
    let A := 2 * (r:ℝ)
    let B := 2 * (n:ℝ) - 2 * r + 1
    R m n r * B ≤ term m n r * A * (B+1) * (gap n r + 2) * (gap n r + 1) := by
  cases r with
  | zero => simp [R]
  | succ r =>
    intro A B
    have hg := gap_nn hr
    have ht := term_pos hm hr
    have hn : 2 * ((r+1:ℕ) : ℝ) ≤ n := by exact_mod_cast hr
    have ha : 0 ≤ A := by unfold A; positivity
    have hb : 0 < B := by unfold B; linarith
    have hp : 0 < (m:ℝ) + B := by positivity
    have hr' : term m n r * (A-1) * B * ((m:ℝ)+B) =
        term m n (r+1) * A * (B+1) * ((m:ℝ)+A-2) := ratio hm hr
    have hle : term m n r * (A-1) * B ≤ term m n (r+1) * A * (B+1) := by
      apply le_of_mul_le_mul_right _ hp
      rw [hr']
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      unfold A B
      linarith
    have hp₁ := mul_le_mul_of_nonneg_right hle (show 0 ≤ gap n (r+1) + 2 by linarith)
    have hp₂ := mul_le_mul_of_nonneg_right hp₁ (show 0 ≤ gap n (r+1) + 1 by linarith)
    rw [R, show gap n r = gap n (r+1) + 2 by unfold gap; push_cast; ring]
    refine le_trans (le_of_eq ?_) hp₂
    unfold A
    push_cast
    ring

theorem step_uniform {m n r : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 2*r ≤ n) :
    upperCoeff m n * T m n r ≤
      3 * delta m n r + (R m n (r+1) - R m n r) := by
  let B := 2 * (n:ℝ) - 2 * r + 1
  have hb : 0 < B := by
    have : 2 * (r:ℝ) ≤ n := by exact_mod_cast hr
    unfold B
    linarith
  have hw : T m n r * B = (2 * gap n r + 1) * term m n r := by
    unfold T weight gap
    change (_ / B * _) * B = _
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hb
  rw [(point hm hn hr).2.2.1, add_mul, sub_mul (R m n (r+1)), mul_assoc (upperCoeff m n),
    mul_assoc (3:ℝ), mul_assoc (cap m n - sqgap n r), hw, show R m n (r+1) = term m n r * (2 * (r:ℝ) + 1) * gap n r * (gap n r - 1) from rfl]
  have h := prev_bound hm hr
  dsimp only at h
  unfold B upperCoeff cap sqgap gap
  unfold gap at h
  linarith only [h]

theorem finite_upper (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    upperCoeff m n * acClosedBS m n ≤ 3 * (((n:ℝ)+1)*((m:ℝ)+n-1)) := by
  have hs := Finset.sum_le_sum (s := Finset.range (n/2+1))
    (fun r hr => step_uniform hm hn (r:=r) (by rw [Finset.mem_range] at hr; omega))
  rw [← Finset.mul_sum, ← total, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub, last_R, show R m n 0 = 0 from rfl, sub_zero, add_zero] at hs
  unfold delta at hs
  rw [Finset.sum_range_sub, show Q m n 0 = 0 from rfl, sub_zero] at hs
  exact hs.trans_eq (congrArg (fun b => 3 * b) (boundary hm n))

theorem uniform (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    acClosedBS m n ≤ 3 * ((m:ℝ)+n)/n := by
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : ((n:ℝ)+1) * n ≤ upperCoeff m n := by unfold upperCoeff; linarith
  have hu : 0 < upperCoeff m n := lt_of_lt_of_le (by positivity) hs
  apply le_of_mul_le_mul_left _ hu
  refine le_trans (finite_upper m n hm hn) ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<n)]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ (m:ℝ)+n by positivity),
    mul_pos (by positivity : (0:ℝ)<n+1) (by positivity : (0:ℝ)<n)]

end PLimit

namespace PLimit
theorem ac_eq_closed {m n : ℕ} (h : lxeRef (n0proj m n) = lxeClosedBS m n) :
    AC m n = acClosedBS m n := by
  rw [AC, acAvg, occ_card, h, acClosedBS]

/-- This implication takes Proposition 3 as a premise. -/
theorem bridge
    (closed : ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n → acClosedBS m n ≤ 3 * ((m:ℝ)+n)/n)
    (prop3 : ∀ (m n : ℕ), 1 ≤ m → n ≤ m →
      lxeRef (n0proj m n) =
        (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
          ∑ r ∈ Finset.range (n / 2 + 1),
            (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
              ((Nat.choose (2 * r) r : ℝ) /
                ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
                  poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r))))
    (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hm : 2 ≤ m) :
    AC m n ≤ 8 * (m : ℝ) / n + 9 := by
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm
  rw [ac_eq_closed (prop3 m n hm' hnm)]
  apply (closed m n hm' hn).trans
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) m]

end PLimit


/- Adapted from our accepted PhotonicLXEB.lemma_3 submission
5e26c64e-1d27-48f8-8384-ba63bd7377c0, including its tensor,
indicator and continuity lemmas. The new aggregate estimate uses
an external positive upper bound on the scaled moment. -/

namespace PhotonicLXEB

open Matrix

/-- In each tensor coordinate the Gram matrix is the identity. -/
private lemma tensor_gram {m n : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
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

private lemma perm_tensor_comm {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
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

private lemma sym_tensor_comm {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    symProj m n * tensorPow A n = tensorPow A n * symProj m n := by
  unfold symProj
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  simp_rw [perm_tensor_comm]

/-- The total output weight follows from Fock resolution on the symmetric subspace. -/
theorem out_normalized {m n : ℕ} (ρ : Op m n) (hρ : IsSymState ρ)
    (hcomp : (∑ v ∈ occPatterns m n, fockProj (n := n) v) = symProj m n)
    (U : Matrix.unitaryGroup (Fin m) ℂ) :
    ∑ v ∈ occPatterns m n, outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v = 1 := by
  let T := tensorPow (U : Matrix (Fin m) (Fin m) ℂ) n
  have hc : symProj m n * T = T * symProj m n := sym_tensor_comm _
  have hT : Tᴴ * T = 1 := tensor_gram U
  have hs : symProj m n * (T * ρ * Tᴴ) = T * ρ * Tᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc T, hρ.2]
  change (∑ v ∈ occPatterns m n, (Matrix.trace (T * ρ * Tᴴ * fockProj v)).re) = _
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hcomp,
    Matrix.trace_mul_comm, hs, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hT, one_mul, hρ.1.2, Complex.one_re]

end PhotonicLXEB

namespace PhotonicPaley

open MeasureTheory

/-- The estimate needs only an almost-everywhere measurable representative
for the indicator. The final event still uses the original function. -/
lemma one_estimate {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ)
    (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    2*t*((∫ ω, f ω ∂μ) - c) ≤ t^2 * (∫ ω, f ω ^ 2 ∂μ) + μ.real {ω | c ≤ f ω} := by
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable g := hf.aestronglyMeasurable.measurable_mk
  let E := {ω | c ≤ g ω}
  have hs : MeasurableSet E := measurableSet_le measurable_const hm
  have he' : {ω | c ≤ f ω} =ᵐ[μ] E := by
    filter_upwards [he] with ω hω
    show (c ≤ f ω) = (c ≤ g ω)
    rw [hω]
  have hi : Integrable (fun ω => 2*t*(f ω - c)) μ :=
    (hf.sub (integrable_const c)).const_mul _
  have hj : Integrable (fun ω => t^2 * f ω ^ 2) μ := hf2.const_mul _
  have hk : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator hs
  have h : (∫ ω, 2*t*(f ω-c) ∂μ) ≤
      ∫ ω, t^2 * f ω ^ 2 + E.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    apply integral_mono_ae hi (hj.add hk)
    filter_upwards [he] with ω hω
    show 2*t*(f ω - c) ≤ t^2 * f ω ^ 2 + E.indicator (fun _ => (1 : ℝ)) ω
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_mem hw]
      nlinarith [sq_nonneg (t*f ω - 1), mul_nonneg hc ht]
    · rw [Set.indicator_of_notMem hw, add_zero]
      have hl : f ω < c := hω ▸ lt_of_not_ge hw
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hl.le))
        (by positivity)
  rw [integral_const_mul, integral_sub hf (integrable_const _), integral_const,
    integral_add hj hk, integral_const_mul, integral_indicator_const _ hs] at h
  rw [measureReal_congr he']
  simpa using h


/-- Optimize the threshold estimate with a positive upper bound K.
This choice does not divide by the second moment. -/
theorem finite_upper {α ι : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Finset ι) (f : ι → α → ℝ) (h1 : ∀ ω, ∑ i ∈ s, f i ω = 1)
    (hint : ∀ i, Integrable (f i) μ)
    (h2 : ∀ i, Integrable (fun ω => (f i ω)^2) μ)
    (K : ℝ) (hk : 0 < K) (hu : (s.card:ℝ) * (∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ) ≤ K)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (1-τ)^2 / K ≤ ((s.card:ℝ))⁻¹ * ∑ i ∈ s, μ.real {ω | τ / (s.card:ℝ) ≤ f i ω} := by
  let m : ℝ := s.card
  let M := ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ
  let P := ∑ i ∈ s, μ.real {ω | τ / m ≤ f i ω}
  change (1-τ)^2 / K ≤ m⁻¹ * P
  have hmean : (∑ i ∈ s, ∫ ω, f i ω ∂μ) = 1 := by
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    simp [h1]
  have hm : 0 < m := by
    apply Nat.cast_pos.mpr
    apply Nat.pos_of_ne_zero
    intro h
    simp [Finset.card_eq_zero.mp h] at hmean
  have hM : M ≤ K / m := (le_div_iff₀ hm).2 (by rw [mul_comm]; exact hu)
  let t := (1-τ) * m / K
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.mpr hτ.2) hm.le) hk.le
  have hc : 0 ≤ τ / m := div_nonneg hτ.1 hm.le
  have hsum : 2*t*(1-τ) ≤ t^2 * M + P := by
    have h := Finset.sum_le_sum (s := s)
      (fun i _ => one_estimate μ (f i) (hint i) (h2 i) (τ/m) t hc ht)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hmean, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have hmul : (s.card : ℝ) * (τ/m) = τ := mul_div_cancel₀ τ hm.ne'
    rw [hmul] at h
    exact h
  calc
    _ = m⁻¹ * (2*t*(1-τ) - t^2*(K/m)) := by unfold t; field_simp; ring
    _ ≤ m⁻¹ * P := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
      linarith only [hsum, mul_le_mul_of_nonneg_left hM (sq_nonneg t)]

end PhotonicPaley

namespace PhotonicLXEB
open MeasureTheory Matrix

lemma out_continuous {m n : ℕ} (ρ : Op m n) (v : Fin m → ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ =>
      outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v) := by
  simp only [outProb, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tensorPow,
    Matrix.of_apply, Matrix.conjTranspose_apply]
  have h (i j : Fin m) : Continuous (fun U : Matrix.unitaryGroup (Fin m) ℂ =>
      (U : Matrix (Fin m) (Fin m) ℂ) i j) := by
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul
  · apply continuous_finsetSum
    intro l _
    apply Continuous.mul _ continuous_const
    exact continuous_finsetProd _ (fun a _ => h (i a) (l a))
  · apply Continuous.star
    exact continuous_finsetProd _ (fun a _ => h (j a) (k a))

end PhotonicLXEB
open PhotonicLXEB MeasureTheory QAdvFew.PoQOracle.Supplement

namespace PLimit

theorem probability (m n : ℕ) (hn : 1 ≤ n) (ρ : Op m n) (hρ : IsSymState ρ)
    (K : ℝ) (hk : 0 < K) (hu : acAvg ρ ≤ K)
    (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - τ)^2 / K ≤ prJoint m n
        {p | τ / ((occPatterns m n).card : ℝ) ≤ outProb ρ (p.1 : Matrix (Fin m) (Fin m) ℂ) p.2} := by
  let μ := haarU (Fin m)
  let f : (Fin m → ℕ) → Matrix.unitaryGroup (Fin m) ℂ → ℝ :=
    fun v U => outProb ρ (U : Matrix (Fin m) (Fin m) ℂ) v
  have h1 : ∀ U, ∑ v ∈ occPatterns m n, f v U = 1 :=
    out_normalized ρ hρ (fock_complete m n)
  have hc (v : Fin m → ℕ) : Continuous (f v) := out_continuous ρ v
  have hint (v) : Integrable (f v) μ :=
    (hc v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq (v) : Integrable (fun U => (f v U)^2) μ :=
    ((hc v).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact PhotonicPaley.finite_upper μ (occPatterns m n) f h1 hint hsq K hk hu τ hτ

end PLimit

namespace PhotonicLXEB
def P3Goal : Prop := ∀ (m n : ℕ) (_hm : 1 ≤ m) (_hnm : n ≤ m),
    lxeRef (n0proj m n) =
      (2 : ℝ) ^ n * (Nat.factorial n : ℝ) *
        ∑ r ∈ Finset.range (n / 2 + 1),
          (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1) *
            ((Nat.choose (2 * r) r : ℝ) /
              ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
                poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r)))
def RootGoal : Prop :=
    (∀ m n : ℕ, 1 ≤ n → n ≤ m → AC m n ≤ 8 * (m : ℝ) / n + 9) ∧
    (∀ m n : ℕ, 1 ≤ n → n ≤ m → ∀ τ : ℝ, τ ∈ Set.Icc (0 : ℝ) 1 →
      (1 - τ) ^ 2 / (8 * (m : ℝ) / n + 9) ≤
        prJoint m n
          {p | τ / ((occPatterns m n).card : ℝ) ≤
            outProb (n0proj m n) (p.1 : Matrix (Fin m) (Fin m) ℂ) p.2}) ∧
    (∀ c : ℝ, ∀ mseq : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → n ≤ mseq n ∧ (mseq n : ℝ) ≤ c * n) →
      IsAvgAnticonc mseq fun n => n0proj (mseq n) n)

theorem via_Prop3 (p : P3Goal) : RootGoal := by
  have h (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
      AC m n ≤ 8 * (m:ℝ) / n + 9 := by
    have hm := hn.trans hnm
    rw [PLimit.ac_eq_closed (p m n hm hnm)]
    apply (PLimit.uniform m n hm hn).trans
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨h, ?_, ?_⟩
  · intro m n hn hnm τ hτ
    exact PLimit.probability m n hn _ (PLimit.input m n hnm) _ (by positivity) (h m n hn hnm) τ hτ
  · intro c f hf
    have hc : 1 ≤ c := by
      have a := (hf 1 le_rfl).1
      have b := (hf 1 le_rfl).2
      have ha : (1:ℝ) ≤ f 1 := by exact_mod_cast a
      norm_num at b
      exact ha.trans b
    refine ⟨fun n hn => PLimit.input _ n (hf n hn).1, 8*c+9, by linarith, ?_⟩
    intro n hn τ hτ
    obtain ⟨h1,h2⟩ := hf n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hbound : AC (f n) n ≤ 8*c+9 := by
      apply (h (f n) n hn h1).trans
      have hx : 8*(f n:ℝ)/n ≤ 8*c := (div_le_iff₀ hn').mpr (by linarith)
      linarith
    exact PLimit.probability _ n hn _ (PLimit.input _ n h1) (8*c+9) (by linarith) hbound τ hτ
end PhotonicLXEB

theorem solution :
    (∀ m n : ℕ, 1 ≤ n → n ≤ m → AC m n ≤ 8 * (m : ℝ) / n + 9) ∧
    (∀ m n : ℕ, 1 ≤ n → n ≤ m → ∀ τ : ℝ, τ ∈ Set.Icc (0 : ℝ) 1 →
      (1 - τ) ^ 2 / (8 * (m : ℝ) / n + 9) ≤
        prJoint m n
          {p | τ / ((occPatterns m n).card : ℝ) ≤
            outProb (n0proj m n) (p.1 : Matrix (Fin m) (Fin m) ℂ) p.2}) ∧
    (∀ c : ℝ, ∀ mseq : ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → n ≤ mseq n ∧ (mseq n : ℝ) ≤ c * n) →
      IsAvgAnticonc mseq fun n => n0proj (mseq n) n) := by
  exact PhotonicLXEB.via_Prop3 p3_standalone
