-- Prove2me | solution 1 for ObfArbQC.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:35:47.071097+00:00
-- url     : https://prove2.me/submissions/954dc9de-cc3d-40e7-a875-2b05145fb6cb

import Mathlib
import Definitions.hex_ee.hex_1a.Def_ObfArbQC_Ext_Defs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Matrix ComplexOrder

noncomputable section

open ObfArbQC
open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

namespace L49Aux


/-! ### Right multiplication by coordinate unitaries -/

lemma geom_sum_two (m : ℕ) : ∀ k, k ≤ m →
    ∑ j ∈ Finset.range k, 2 ^ (m - 1 - j) = 2 ^ m - 2 ^ (m - k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : 2 ^ (m - k) = 2 * 2 ^ (m - 1 - k) := by
      rw [← pow_succ']; congr 1; omega
    have h2 : 2 ^ (m - (k + 1)) = 2 ^ (m - 1 - k) := by congr 1; omega
    have h3 : 2 ^ (m - k) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h2]; omega

lemma ones_not_mem_ancT (m n : ℕ) (hnm : n ≤ m) (z : Bits m)
    (hz : ∀ i : Fin m, (i : ℕ) < m - n → z i = true) : z ∉ ancT m n := by
  intro hmem
  simp only [ancT, lowCoords, Set.mem_ofPred_eq] at hmem
  have hge : 2 ^ m - 2 ^ n ≤ bval z := by
    unfold bval
    have hsub : ∑ i : Fin m, (if (i : ℕ) < m - n then 2 ^ (m - 1 - (i : ℕ)) else 0) ≤
        ∑ i : Fin m, (if z i then 2 ^ (m - 1 - (i : ℕ)) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (i : ℕ) < m - n
      · rw [if_pos hi, if_pos (hz i hi)]
      · rw [if_neg hi]; exact Nat.zero_le _
    refine le_trans ?_ hsub
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < m - n then 2 ^ (m - 1 - i) else 0) m]
    rw [← Finset.sum_filter, show (Finset.range m).filter (fun i => i < m - n) = Finset.range (m - n) by
      ext i; simp; omega]
    rw [geom_sum_two m (m - n) (by omega), show m - (m - n) = n by omega]
  omega

lemma coord_col {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) (U : UGrp ι)
    (hU : IsCoordUnitary T U) (x : ι) (hx : x ∉ T) (y : ι) :
    (U : Op ι) y x = if y = x then 1 else 0 := by
  have h := congrFun (hU x hx) y
  simp only [Matrix.mulVec, dotProduct, ket] at h
  rw [Finset.sum_eq_single x] at h
  · simpa using h
  · intro b _ hb; simp [hb]
  · simp

lemma coord_fix_ancOnes (m n : ℕ) (hnm : n ≤ m) (U : UGrp (Bits m))
    (hU : IsCoordUnitary (ancT m n) U) (ρ : QOp n) :
    (U : QOp m) * ancOnes m ρ * (U : QOp m)ᴴ = ancOnes m ρ := by
  set S : Bits m → Prop := fun z => ∀ i : Fin m, (i : ℕ) < m - n → z i = true with hS
  have hcol : ∀ z, S z → ∀ y, (U : QOp m) y z = if y = z then 1 else 0 :=
    fun z hz y => coord_col _ U hU z (ones_not_mem_ancT m n hnm z hz) y
  have hA : ∀ z z', ¬ S z → ancOnes m ρ z z' = 0 := by
    intro z z' hz; simp only [ancOnes]; rw [if_neg]; intro h; exact hz h.1
  have hA' : ∀ z z', ¬ S z' → ancOnes m ρ z z' = 0 := by
    intro z z' hz; simp only [ancOnes]; rw [if_neg]; intro h; exact hz h.2
  have h1 : (U : QOp m) * ancOnes m ρ = ancOnes m ρ := by
    ext y z'
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hy : S y
      · rw [hcol y hy y, if_pos rfl, one_mul]
      · rw [hA y z' hy, mul_zero]
    · intro b _ hb
      by_cases hbS : S b
      · rw [hcol b hbS y, if_neg (Ne.symm hb), zero_mul]
      · rw [hA b z' hbS, mul_zero]
    · simp
  have h2 : ancOnes m ρ * (U : QOp m)ᴴ = ancOnes m ρ := by
    ext z y
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hy : S y
      · rw [Matrix.conjTranspose_apply, hcol y hy y, if_pos rfl, star_one, mul_one]
      · rw [hA' z y hy, zero_mul]
    · intro b _ hb
      by_cases hbS : S b
      · rw [Matrix.conjTranspose_apply, hcol b hbS y, if_neg (Ne.symm hb), star_zero, mul_zero]
      · rw [hA' z b hbS, zero_mul]
    · simp
  rw [h1, h2]

/-! ### Left multiplication by `U ⊗ I` -/

lemma splitBits_apply (r n' : ℕ) (y : Bits (r + n')) :
    splitBits r n' y = (fun i => y (Fin.castAdd n' i), fun j => y (Fin.natAdd r j)) := by
  rfl

lemma joinLast_eq_split (r n' : ℕ) (u : Bits (r + n' - n')) (v : Bits n') :
    joinLast n' u v = (splitBits r n').symm (fun i => u (Fin.cast (by omega) i), v) := by
  rw [Equiv.eq_symm_apply, splitBits_apply]
  apply Prod.ext
  · funext i
    simp only [joinLast]
    have h' : ((Fin.castAdd n' i : Fin (r + n')) : ℕ) < r + n' - n' := by simp
    rw [dif_pos h']
    congr 1
  · funext j
    simp only [joinLast]
    have h' : ¬ ((Fin.natAdd r j : Fin (r + n')) : ℕ) < r + n' - n' := by simp
    rw [dif_neg h']
    congr 1; ext; simp

lemma kron_entry (r n' : ℕ) (U : QOp r) (B : QOp n') (a a1 : Bits r) (b b1 : Bits n') :
    kronBits U B ((splitBits r n').symm (a, b)) ((splitBits r n').symm (a1, b1)) = U a a1 * B b b1 := by
  simp [kronBits, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

lemma sum_split (r n' : ℕ) (f : Bits (r + n') → ℂ) :
    ∑ z, f z = ∑ a, ∑ b, f ((splitBits r n').symm (a, b)) := by
  rw [← Equiv.sum_comp (splitBits r n').symm, Fintype.sum_prod_type]

lemma ptrace_split (r n' : ℕ) (Y : QOp (r + n')) (v v' : Bits n') :
    ptraceLast n' Y v v' = ∑ a : Bits r, Y ((splitBits r n').symm (a, v)) ((splitBits r n').symm (a, v')) := by
  unfold ptraceLast
  simp only [joinLast_eq_split]
  let e : Bits (r + n' - n') ≃ Bits r :=
    { toFun := fun u i => u (Fin.cast (by omega) i)
      invFun := fun a i => a (Fin.cast (by omega) i)
      left_inv := fun u => by funext i; simp
      right_inv := fun a => by funext i; simp }
  exact Equiv.sum_comp e (fun a => Y ((splitBits r n').symm (a, v)) ((splitBits r n').symm (a, v')))

lemma ptrace_kron (r n' : ℕ) (U : QOp r) (hU : star U * U = 1) (X : QOp (r + n')) :
    ptraceLast n' (kronBits U (1 : QOp n') * X * (kronBits U (1 : QOp n'))ᴴ) = ptraceLast n' X := by
  ext v v'
  rw [ptrace_split, ptrace_split]
  have hY : ∀ a, (kronBits U (1 : QOp n') * X * (kronBits U (1 : QOp n'))ᴴ)
      ((splitBits r n').symm (a, v)) ((splitBits r n').symm (a, v')) =
      ∑ a2, (∑ a1, U a a1 * X ((splitBits r n').symm (a1, v)) ((splitBits r n').symm (a2, v'))) *
        star (U a a2) := by
    intro a
    rw [Matrix.mul_apply, sum_split r n']
    refine Finset.sum_congr rfl (fun a2 _ => ?_)
    rw [Finset.sum_eq_single v']
    · rw [Matrix.mul_apply, sum_split r n', Matrix.conjTranspose_apply, kron_entry]
      simp only [Matrix.one_apply, if_true, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun a1 _ => ?_)
      rw [Finset.sum_eq_single v]
      · rw [kron_entry]; simp
      · intro b _ hb; rw [kron_entry]; simp [Ne.symm hb]
      · simp
    · intro b _ hb
      rw [Matrix.conjTranspose_apply, kron_entry]
      simp [Ne.symm hb]
    · simp
  simp only [hY]
  have hUU : ∀ a1 a2, ∑ a, star (U a a2) * U a a1 = if a2 = a1 then 1 else 0 := by
    intro a1 a2
    have := congrFun (congrFun hU a2) a1
    rw [Matrix.mul_apply] at this
    simp only [Matrix.star_apply] at this
    rw [this, Matrix.one_apply]
  set Y : Bits r → Bits r → ℂ := fun a1 a2 =>
    X ((splitBits r n').symm (a1, v)) ((splitBits r n').symm (a2, v')) with hYdef
  have hstep : ∀ a, ∑ a2, (∑ a1, U a a1 * Y a1 a2) * star (U a a2) =
      ∑ a1, ∑ a2, Y a1 a2 * (star (U a a2) * U a a1) := by
    intro a
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
    ring
  show ∑ a, ∑ a2, (∑ a1, U a a1 * Y a1 a2) * star (U a a2) = ∑ a1, Y a1 a1
  simp only [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a1 _ => ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hUU]
  rw [Finset.sum_eq_single a1]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ### Splitting bit strings -/

/-- The first `m − j` bits. -/
def fstBits {m : ℕ} (j : ℕ) (y : Bits m) : Bits (m - j) := fun i => y ⟨i, by omega⟩

lemma fst_joinLast {m j : ℕ} (u : Bits (m - j)) (v : Bits j) : fstBits j (joinLast j u v) = u := by
  funext i
  simp only [fstBits, joinLast]
  rw [dif_pos i.2]

lemma last_joinLast {m j : ℕ} (hj : j ≤ m) (u : Bits (m - j)) (v : Bits j) :
    lastBits j (joinLast (m := m) j u v) = v := by
  funext t
  simp only [lastBits, joinLast]
  have h1 : m - j + (t : ℕ) < m := by omega
  rw [dif_pos h1]
  rw [dif_neg (by simp)]
  congr 1; ext; simp

lemma joinLast_fst_last {m j : ℕ} (hj : j ≤ m) (y : Bits m) :
    joinLast j (fstBits j y) (lastBits j y) = y := by
  funext i
  simp only [joinLast, fstBits, lastBits]
  by_cases h : (i : ℕ) < m - j
  · rw [dif_pos h]
  · rw [dif_neg h]
    have h1 : m - j + ((i : ℕ) - (m - j)) < m := by omega
    rw [dif_pos h1]
    congr 1; ext; simp; omega

lemma sum_joinLast {m j : ℕ} (hj : j ≤ m) (f : Bits m → ℂ) :
    ∑ y, f y = ∑ u : Bits (m - j), ∑ v : Bits j, f (joinLast j u v) := by
  let e : Bits (m - j) × Bits j ≃ Bits m :=
    { toFun := fun p => joinLast j p.1 p.2
      invFun := fun y => (fstBits j y, lastBits j y)
      left_inv := fun p => by simp [fst_joinLast, last_joinLast hj]
      right_inv := fun y => joinLast_fst_last hj y }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

/-! ### A Kraus representation with at most `2^{n+n'}` operators -/

lemma kraus_square (n n' : ℕ) (Φ : Superop (Bits n) (Bits n')) (hΦ : IsCPTP Φ) :
    ∃ M : (Bits n' × Bits n) → Matrix (Bits n') (Bits n) ℂ,
      (∀ b b', ∑ e, ∑ a, star (M e a b) * M e a b' = if b = b' then 1 else 0) ∧
      (∀ ρ v v', Φ ρ v v' = ∑ b, ∑ b', ρ b b' * ∑ e, M e v b * star (M e v' b')) := by
  obtain ⟨K, Kr, hsum, hΦ⟩ := hΦ
  set vecK : Fin K → (Bits n' × Bits n) → ℂ := fun j p => Kr j p.1 p.2 with hvecK
  set C : Matrix (Bits n' × Bits n) (Bits n' × Bits n) ℂ :=
    ∑ j, Matrix.vecMulVec (vecK j) (star (vecK j)) with hCdef
  have hC : C.PosSemidef := Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_vecMulVec_self_star _)
  have hCe : ∀ a b a' b', C (a, b) (a', b') = ∑ j, Kr j a b * star (Kr j a' b') := by
    intro a b a' b'
    simp [hCdef, Matrix.sum_apply, Matrix.vecMulVec_apply, hvecK]
  have hH := hC.1
  set U := (hH.eigenvectorUnitary : Matrix (Bits n' × Bits n) (Bits n' × Bits n) ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : C = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hC.eigenvalues_nonneg i
  set T := U * Matrix.diagonal (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)) with hT
  have hTT : T * Tᴴ = C := by
    rw [hspec, hT, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, ← Matrix.star_eq_conjTranspose]
    have hd : Matrix.diagonal (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)) *
        Matrix.diagonal (star (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ))) =
        Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext e
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hl0 e)]
    rw [show U * Matrix.diagonal (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)) *
        (Matrix.diagonal (star (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ))) * star U) =
        U * (Matrix.diagonal (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)) *
        Matrix.diagonal (star (fun e => ((Real.sqrt (lam e) : ℝ) : ℂ)))) * star U by
      simp only [Matrix.mul_assoc], hd]
  refine ⟨fun e a b => T (a, b) e, ?_, ?_⟩
  · intro b b'
    have h1 : ∀ a, ∑ e, star (T (a, b) e) * T (a, b') e = C (a, b') (a, b) := by
      intro a; rw [← hTT, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun e _ => ?_); rw [Matrix.conjTranspose_apply]; ring
    rw [Finset.sum_comm]
    simp only [h1, hCe]
    have h3 := congrFun (congrFun hsum b) b'
    rw [Matrix.sum_apply] at h3
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h3
    rw [Matrix.one_apply] at h3
    rw [← h3, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => ?_)); ring
  · intro ρ v v'
    rw [hΦ ρ]
    have h2 : ∀ b b', ∑ e, T (v, b) e * star (T (v', b') e) = ∑ j, Kr j v b * star (Kr j v' b') := by
      intro b b'; rw [← hCe, ← hTT, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun e _ => ?_); rw [Matrix.conjTranspose_apply]
    simp only [h2]
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b'; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ =>
      Finset.sum_congr rfl (fun j _ => ?_)))
    ring

lemma collapse {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ι : α ↪ β) (x y : α → ℂ) :
    ∑ u, (∑ e, if ι e = u then x e else 0) * star (∑ e, if ι e = u then y e else 0) =
      ∑ e, x e * star (y e) := by
  have hz : ∀ u, u ∉ Finset.univ.map ι →
      (∑ e, if ι e = u then x e else 0) * star (∑ e, if ι e = u then y e else 0) = 0 := by
    intro u hu
    have h0 : ∀ e, ι e ≠ u := fun e he => hu (Finset.mem_map.2 ⟨e, Finset.mem_univ _, he⟩)
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) (fun u _ hu => hz u hu),
    Finset.sum_map]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hs : ∀ f : α → ℂ, (∑ e', if ι e' = ι e then f e' else 0) = f e := by
    intro f
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (ι.injective h))]
    · simp
  rw [hs x, hs y]

lemma ancCond_iff {m n : ℕ} (z : Bits m) :
    (∀ i : Fin m, (i : ℕ) < m - n → z i = true) ↔ fstBits n z = fun _ => true := by
  constructor
  · intro h; funext i; exact h ⟨i, by omega⟩ i.2
  · intro h i hi
    have := congrFun h ⟨i, hi⟩
    simpa [fstBits] using this

lemma extSet_nonempty (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (hΦ : IsCPTP Φ) : (extSet r n n' Φ).Nonempty := by
  obtain ⟨M, hM1, hM2⟩ := kraus_square n n' Φ hΦ
  have hn'm : n' ≤ r + n' := by omega
  have hnm : n ≤ r + n' := by omega
  have hcard : Fintype.card (Bits n' × Bits n) ≤ Fintype.card (Bits (r + n' - n')) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  -- the Stinespring vectors
  obtain ⟨w, hw⟩ : ∃ w : Bits n → Bits (r + n') → ℂ, w = fun b y =>
    ∑ e, if ι e = fstBits n' y then M e (lastBits n' y) b else 0 := ⟨_, rfl⟩
  have hwj : ∀ b u v, w b (joinLast n' u v) = ∑ e, if ι e = u then M e v b else 0 := by
    intro b u v
    rw [hw]; simp only [fst_joinLast, last_joinLast hn'm]
  have hworth : ∀ b b', ∑ y, star (w b y) * w b' y = if b = b' then 1 else 0 := by
    intro b b'
    rw [sum_joinLast hn'm]
    simp only [hwj]
    rw [Finset.sum_comm]
    have : ∀ v, ∑ u : Bits (r + n' - n'), star (∑ e, if ι e = u then M e v b else 0) *
        (∑ e, if ι e = u then M e v b' else 0) = ∑ e, star (M e v b) * M e v b' := by
      intro v
      have := collapse ι (fun e => M e v b') (fun e => M e v b)
      calc ∑ u : Bits (r + n' - n'), star (∑ e, if ι e = u then M e v b else 0) *
            (∑ e, if ι e = u then M e v b' else 0)
          = ∑ u : Bits (r + n' - n'), (∑ e, if ι e = u then M e v b' else 0) *
              star (∑ e, if ι e = u then M e v b else 0) :=
            Finset.sum_congr rfl (fun u _ => mul_comm _ _)
        _ = ∑ e, M e v b' * star (M e v b) := this
        _ = ∑ e, star (M e v b) * M e v b' := Finset.sum_congr rfl (fun e _ => mul_comm _ _)
    simp only [this]
    rw [Finset.sum_comm]
    exact hM1 b b'
  -- the orthonormal basis extension
  set S : Set (Bits (r + n')) := {z | fstBits n z = fun _ => true} with hS
  obtain ⟨vfun, hvfun⟩ : ∃ vfun : Bits (r + n') → EuclideanSpace ℂ (Bits (r + n')),
      vfun = fun z => WithLp.toLp 2 (w (lastBits n z)) := ⟨_, rfl⟩
  have hinner : ∀ b b', inner ℂ (WithLp.toLp 2 (w b) : EuclideanSpace ℂ (Bits (r + n')))
      (WithLp.toLp 2 (w b')) = if b = b' then 1 else 0 := by
    intro b b'
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct, ← hworth]
    exact Finset.sum_congr rfl (fun y _ => by rw [Pi.star_apply, mul_comm])
  have hlb : ∀ z ∈ S, ∀ z' ∈ S, lastBits n z = lastBits n z' → z = z' := by
    intro z hz z' hz' heq
    have hz1 : fstBits n z = fun _ => true := hz
    have hz2 : fstBits n z' = fun _ => true := hz'
    rw [← joinLast_fst_last hnm z, ← joinLast_fst_last hnm z', hz1, hz2, heq]
  have horth : Orthonormal ℂ (S.domRestrict vfun) := by
    rw [orthonormal_iff_ite]
    intro z z'
    show inner ℂ (vfun z) (vfun z') = _
    rw [hvfun]
    simp only []
    rw [hinner]
    by_cases hzz : z = z'
    · subst hzz; simp
    · rw [if_neg hzz, if_neg]; intro heq; exact hzz (Subtype.ext (hlb z z.2 z' z'.2 heq))
  obtain ⟨bas, hbas⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Bits (r + n')) (Bits (r + n')) ℂ,
      V = Matrix.of fun y z => WithLp.ofLp (bas z) y := ⟨_, rfl⟩
  have hVu : V ∈ Matrix.unitaryGroup (Bits (r + n')) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext z z'
    have h1 := (orthonormal_iff_ite.1 bas.orthonormal) z z'
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1, hV]
    simp only [Matrix.star_apply, Matrix.of_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)
  have hVS : ∀ b y, V y (joinLast n (fun _ => true) b) = w b y := by
    intro b y
    have hmem : joinLast n (fun _ => true) b ∈ S := by
      show fstBits n _ = _; rw [fst_joinLast]
    rw [hV, Matrix.of_apply, hbas _ hmem, hvfun]
    simp only [WithLp.ofLp_toLp, last_joinLast hnm]
  refine ⟨⟨V, hVu⟩, ?_⟩
  intro ρ
  show extMap (r + n') n n' V ρ = Φ ρ
  have hA : ∀ u1 b u2 b', ancOnes (r + n') ρ (joinLast n u1 b) (joinLast n u2 b') =
      if u1 = (fun _ => true) ∧ u2 = (fun _ => true) then ρ b b' else 0 := by
    intro u1 b u2 b'
    simp only [ancOnes, ancCond_iff, fst_joinLast, last_joinLast hnm]
  have hVA : ∀ y b', (V * ancOnes (r + n') ρ) y (joinLast n (fun _ => true) b') =
      ∑ b, w b y * ρ b b' := by
    intro y b'
    rw [Matrix.mul_apply, sum_joinLast hnm, Finset.sum_eq_single (fun _ => true)]
    · refine Finset.sum_congr rfl (fun b _ => ?_); rw [hA, if_pos ⟨rfl, rfl⟩, hVS]
    · intro u1 _ hu1; apply Finset.sum_eq_zero; intro b _
      rw [hA, if_neg (fun h => hu1 h.1), mul_zero]
    · simp
  have hVA0 : ∀ y u2 b', u2 ≠ (fun _ => true) →
      (V * ancOnes (r + n') ρ) y (joinLast n u2 b') = 0 := by
    intro y u2 b' hu2
    rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro z _
    rw [← joinLast_fst_last hnm z, hA, if_neg (fun h => hu2 h.2), mul_zero]
  have hVAV : ∀ y y', (V * ancOnes (r + n') ρ * Vᴴ) y y' =
      ∑ b, ∑ b', w b y * ρ b b' * star (w b' y') := by
    intro y y'
    rw [Matrix.mul_apply, sum_joinLast hnm, Finset.sum_eq_single (fun _ => true)]
    · simp only [hVA, Matrix.conjTranspose_apply, hVS, Finset.sum_mul]
      rw [Finset.sum_comm]
    · intro u2 _ hu2
      apply Finset.sum_eq_zero; intro b' _
      rw [hVA0 y u2 b' hu2, zero_mul]
    · simp
  ext v v'
  simp only [extMap, ptraceLast, hVAV]
  rw [hM2, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  simp only [hwj]
  rw [← collapse ι (fun e => M e v b) (fun e => M e v' b'), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  ring


theorem lemma48 (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (hΦ : IsCPTP Φ) :
    (extSet r n n' Φ).Nonempty ∧
    (∀ V ∈ extSet r n n' Φ, ∀ U : UGrp (Bits r), kronIdU n' U * V ∈ extSet r n n' Φ) ∧
    (∀ V ∈ extSet r n n' Φ, ∀ U' : UGrp (Bits (r + n')),
      IsCoordUnitary (ancT (r + n') n) U' → V * U' ∈ extSet r n n' Φ) := by
  refine ⟨extSet_nonempty r n n' h Φ hΦ, ?_, ?_⟩
  · intro V hV U ρ
    have hU : star (U : QOp r) * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hcoe : ((kronIdU n' U * V : UGrp (Bits (r + n'))) : QOp (r + n')) =
        kronBits (U : QOp r) (1 : QOp n') * (V : QOp (r + n')) := rfl
    show extMap (r + n') n n' ((kronIdU n' U * V : UGrp (Bits (r + n'))) : QOp (r + n')) ρ = Φ ρ
    rw [hcoe]
    unfold extMap
    rw [Matrix.conjTranspose_mul,
      show kronBits (U : QOp r) (1 : QOp n') * (V : QOp (r + n')) * ancOnes (r + n') ρ *
        ((V : QOp (r + n'))ᴴ * (kronBits (U : QOp r) (1 : QOp n'))ᴴ) =
        kronBits (U : QOp r) (1 : QOp n') * ((V : QOp (r + n')) * ancOnes (r + n') ρ *
          (V : QOp (r + n'))ᴴ) * (kronBits (U : QOp r) (1 : QOp n'))ᴴ by
        simp only [Matrix.mul_assoc],
      ptrace_kron r n' (U : QOp r) hU]
    exact hV ρ
  · intro V hV U' hU' ρ
    show extMap (r + n') n n' ((V * U' : UGrp (Bits (r + n'))) : QOp (r + n')) ρ = Φ ρ
    have hcoe : ((V * U' : UGrp (Bits (r + n'))) : QOp (r + n')) =
        (V : QOp (r + n')) * (U' : QOp (r + n')) := rfl
    rw [hcoe]
    unfold extMap
    rw [Matrix.conjTranspose_mul,
      show (V : QOp (r + n')) * (U' : QOp (r + n')) * ancOnes (r + n') ρ *
        ((U' : QOp (r + n'))ᴴ * (V : QOp (r + n'))ᴴ) =
        (V : QOp (r + n')) * ((U' : QOp (r + n')) * ancOnes (r + n') ρ * (U' : QOp (r + n'))ᴴ) *
          (V : QOp (r + n'))ᴴ by simp only [Matrix.mul_assoc],
      coord_fix_ancOnes (r + n') n (by omega) U' hU' ρ]
    exact hV ρ



/-! ### Invariance of the Haar measures -/

instance secondCountable_UGrp (ι : Type) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (UGrp ι) := by
  haveI : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

lemma haarU_map_mul_right (ι : Type) [Fintype ι] [DecidableEq ι] (g : UGrp ι) :
    (haarU ι).map (· * g) = haarU ι := by
  have hmeas : Measurable (· * g : UGrp ι → UGrp ι) := (continuous_mul_right g).measurable
  set μ' := (haarU ι).map (· * g) with hμ'
  haveI : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map _ _
  have : μ'.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [hμ', Measure.map_map (continuous_mul_left h).measurable hmeas]
    have : ((h * ·) ∘ (· * g) : UGrp ι → UGrp ι) = (· * g) ∘ (h * ·) := by
      funext x; simp [mul_assoc]
    rw [this, ← Measure.map_map hmeas (continuous_mul_left h).measurable]
    unfold haarU
    rw [MeasureTheory.map_mul_left_eq_self]
  have h1 := Measure.haarMeasure_unique μ' ⊤
  have h2 : μ' (⊤ : TopologicalSpace.PositiveCompacts (UGrp ι)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top, hμ', Measure.map_apply hmeas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [h1, h2, one_smul]
  rfl

lemma blockMat_mul {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (A B : Matrix T T ℂ) : blockMat T (A * B) = blockMat T A * blockMat T B := by
  simp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma embedU_mul {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (W₁ W₂ : UGrp T) : embedU T (W₁ * W₂) = embedU T W₁ * embedU T W₂ :=
  Subtype.ext (blockMat_mul T (W₁ : Matrix T T ℂ) W₂)

lemma haarOn_map_mul_left {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (W : UGrp T) : (haarOn T).map (embedU T W * ·) = haarOn T := by
  unfold haarOn
  rw [Measure.map_map (continuous_mul_left _).measurable (embedU_continuous T).measurable]
  have : ((embedU T W * ·) ∘ embedU T : UGrp T → UGrp ι) = embedU T ∘ (W * ·) :=
    funext (fun x => (embedU_mul T W x).symm)
  rw [this, ← Measure.map_map (embedU_continuous T).measurable (continuous_mul_left W).measurable]
  unfold haarU
  rw [MeasureTheory.map_mul_left_eq_self]

lemma coord_eq_embedU {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (U : UGrp ι) (hU : IsCoordUnitary T U) : ∃ W : UGrp T, embedU T W = U := by
  have hcol : ∀ z, z ∉ T → ∀ y, (U : Op ι) y z = if y = z then 1 else 0 := by
    intro z hz y
    have h := congrFun (hU z hz) y
    simp only [Matrix.mulVec, dotProduct, ket] at h
    rw [Finset.sum_eq_single z] at h
    · simpa using h
    · intro b _ hb; simp [hb]
    · simp
  have hU1 : star (U : Op ι) * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hrow : ∀ y, y ∉ T → ∀ z, (U : Op ι) y z = if y = z then 1 else 0 := by
    intro y hy z
    have h := congrFun (congrFun hU1 z) y
    rw [Matrix.mul_apply, Finset.sum_eq_single y] at h
    · rw [hcol y hy y, if_pos rfl, mul_one, Matrix.star_apply, Matrix.one_apply] at h
      have h2 := congrArg star h
      rw [star_star] at h2
      rw [h2]
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [if_neg hzy, if_neg (Ne.symm hzy), star_zero]
    · intro b _ hb; rw [hcol y hy b, if_neg hb, mul_zero]
    · simp
  set Wm : Matrix T T ℂ := fun x y => (U : Op ι) x y with hWm
  have hWu : Wm ∈ Matrix.unitaryGroup T ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext x x'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrFun (congrFun hU1 x.1) x'.1
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
    have h0 : ∑ k : {k // ¬ k ∈ T}, star (U : Op ι) x.1 k.1 * (U : Op ι) k.1 x'.1 = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [hrow k.1 k.2 x'.1, if_neg (fun (h : k.1 = x'.1) => k.2 (h ▸ x'.2)), mul_zero]
    rw [h0, add_zero] at h
    have hL : ∑ j, star Wm x j * Wm j x' = ∑ k : T, star (U : Op ι) x.1 k.1 * (U : Op ι) k.1 x'.1 := rfl
    rw [hL, h]
    by_cases hxx : x = x'
    · subst hxx; simp
    · rw [if_neg hxx, if_neg (fun h => hxx (Subtype.ext h))]
  refine ⟨⟨Wm, hWu⟩, ?_⟩
  apply Subtype.ext
  show blockMat T Wm = (U : Op ι)
  ext y z
  by_cases hy : y ∈ T <;> by_cases hz : z ∈ T
  · simp [blockMat, Matrix.reindex_apply, hy, hz, hWm]
    rfl
  · simp [blockMat, Matrix.reindex_apply, hy, hz, hcol z hz y]
    intro h; exact hz (h ▸ hy)
  · simp [blockMat, Matrix.reindex_apply, hy, hz, hrow y hy z]
    intro h; exact hy (h ▸ hz)
  · simp [blockMat, Matrix.reindex_apply, hy, hz, hcol z hz y, Matrix.one_apply]

/-! ### Two factorizations of the same Gram matrix differ by a unitary -/

/-- The unitary matrix whose columns are an orthonormal basis. -/
def obMat {e : Type} [Fintype e] [DecidableEq e] (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) :
    Matrix e e ℂ := Matrix.of fun i j => WithLp.ofLp (A j) i

lemma obMat_star_mul {e : Type} [Fintype e] [DecidableEq e]
    (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) : star (obMat A) * obMat A = 1 := by
  ext z z'
  have h1 := (orthonormal_iff_ite.1 A.orthonormal) z z'
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
  simp only [obMat, Matrix.star_apply, Matrix.of_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)

lemma obMat_mul_star {e : Type} [Fintype e] [DecidableEq e]
    (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) : obMat A * star (obMat A) = 1 :=
  mul_eq_one_comm.1 (obMat_star_mul A)

lemma obMat_mulVec_single {e : Type} [Fintype e] [DecidableEq e]
    (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) (j : e) :
    obMat A *ᵥ Pi.single j 1 = WithLp.ofLp (A j) := by
  funext i
  simp [obMat, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma star_obMat_mulVec {e : Type} [Fintype e] [DecidableEq e]
    (A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)) (j : e) :
    star (obMat A) *ᵥ WithLp.ofLp (A j) = Pi.single j 1 := by
  rw [← obMat_mulVec_single A j, Matrix.mulVec_mulVec, obMat_star_mul, Matrix.one_mulVec]

lemma exists_unitary_of_gram {d e : Type} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    (X Y : Matrix d e ℂ) (h : X * Xᴴ = Y * Yᴴ) :
    ∃ U : Matrix e e ℂ, U ∈ Matrix.unitaryGroup e ℂ ∧ X = Y * U := by
  have hG : (X * Xᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have hH := hG.1
  set P := (hH.eigenvectorUnitary : Matrix d d ℂ) with hP
  have hP1 : star P * P = 1 := Unitary.coe_star_mul_self _
  have hP2 : P * star P = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : X * Xᴴ = P * Matrix.diagonal (fun i => (lam i : ℂ)) * star P := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hG.eigenvalues_nonneg i
  set D := Matrix.diagonal (fun i => (lam i : ℂ)) with hD
  set Xp := Xᴴ * P with hXp
  set Yp := Yᴴ * P with hYp
  have hgram : ∀ Z : Matrix d e ℂ, Z * Zᴴ = X * Xᴴ → (Zᴴ * P)ᴴ * (Zᴴ * P) = D := by
    intro Z hZ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    rw [show star P * Z * (Zᴴ * P) = star P * (Z * Zᴴ) * P by simp only [Matrix.mul_assoc]]
    rw [hZ, hspec]
    rw [show star P * (P * D * star P) * P = (star P * P) * D * (star P * P) by
      simp only [Matrix.mul_assoc]]
    rw [hP1, Matrix.one_mul, Matrix.mul_one]
  have hXX : Xpᴴ * Xp = D := hgram X rfl
  have hYY : Ypᴴ * Yp = D := hgram Y h.symm
  -- column vectors
  set colX : d → EuclideanSpace ℂ e := fun k => WithLp.toLp 2 (fun j => Xp j k) with hcolX
  set colY : d → EuclideanSpace ℂ e := fun k => WithLp.toLp 2 (fun j => Yp j k) with hcolY
  have hinX : ∀ k l, inner ℂ (colX k) (colX l) = D k l := by
    intro k l
    rw [← hXX, hcolX]
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hinY : ∀ k l, inner ℂ (colY k) (colY l) = D k l := by
    intro k l
    rw [← hYY, hcolY]
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hDe : ∀ k l, D k l = if k = l then (lam k : ℂ) else 0 := by
    intro k l; rw [hD, Matrix.diagonal_apply]
  -- normalized nonzero columns
  have horth : ∀ col : d → EuclideanSpace ℂ e, (∀ k l, inner ℂ (col k) (col l) = D k l) →
      Orthonormal ℂ (fun k : {k : d // lam k ≠ 0} =>
        (((Real.sqrt (lam k.1))⁻¹ : ℝ) : ℂ) • col k.1) := by
    intro col hcol
    rw [orthonormal_iff_ite]
    intro k l
    rw [inner_smul_left, inner_smul_right, hcol, hDe]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, if_pos rfl]
      have hpos : 0 < lam k.1 := lt_of_le_of_ne (hl0 k.1) (Ne.symm k.2)
      have hs : Real.sqrt (lam k.1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hsq : Real.sqrt (lam k.1) * Real.sqrt (lam k.1) = lam k.1 := Real.mul_self_sqrt (hl0 k.1)
      have h1 : (Real.sqrt (lam k.1))⁻¹ * ((Real.sqrt (lam k.1))⁻¹ * lam k.1) =
          lam k.1 / (Real.sqrt (lam k.1) * Real.sqrt (lam k.1)) := by ring
      rw [h1, hsq, div_self (ne_of_gt hpos)]
      simp
    · rw [if_neg (fun h => hkl (Subtype.ext h)), if_neg hkl, mul_zero, mul_zero]
  set a := fun k : {k : d // lam k ≠ 0} => (((Real.sqrt (lam k.1))⁻¹ : ℝ) : ℂ) • colX k.1 with ha_def
  set b := fun k : {k : d // lam k ≠ 0} => (((Real.sqrt (lam k.1))⁻¹ : ℝ) : ℂ) • colY k.1 with hb_def
  have ha : Orthonormal ℂ a := horth colX hinX
  have hb : Orthonormal ℂ b := horth colY hinY
  have hcard : Fintype.card {k : d // lam k ≠ 0} ≤ Fintype.card e := by
    have := ha.linearIndependent.fintype_card_le_finrank
    rwa [finrank_euclideanSpace] at this
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hι := ι.injective
  have hext : ∀ c : {k : d // lam k ≠ 0} → EuclideanSpace ℂ e, Orthonormal ℂ c →
      ∃ A : OrthonormalBasis e ℂ (EuclideanSpace ℂ e), ∀ k, A (ι k) = c k := by
    intro c hc
    have hres : (Set.range ι).domRestrict (Function.extend ι c 0) = c ∘ (Equiv.ofInjective ι hι).symm := by
      funext ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := hj
      simp only [Set.domRestrict_apply, Function.comp_apply]
      rw [hι.extend_apply]
      congr 1
      exact ((Equiv.ofInjective ι hι).symm_apply_apply k).symm
    have ho : Orthonormal ℂ ((Set.range ι).domRestrict (Function.extend ι c 0)) := by
      rw [hres]; exact hc.comp _ (Equiv.injective _)
    obtain ⟨A, hA⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by rw [finrank_euclideanSpace])
    refine ⟨A, fun k => ?_⟩
    rw [hA (ι k) ⟨k, rfl⟩, hι.extend_apply]
  obtain ⟨A, hA⟩ := hext a ha
  obtain ⟨B, hB⟩ := hext b hb
  set M := obMat A * star (obMat B) with hM
  have hcols : ∀ k, (fun j => Xp j k) = M *ᵥ (fun j => Yp j k) := by
    intro k
    by_cases hk : lam k = 0
    · have hz : ∀ col : d → EuclideanSpace ℂ e, (∀ k l, inner ℂ (col k) (col l) = D k l) →
          col k = 0 := by
        intro col hcol
        rw [← inner_self_eq_zero (𝕜 := ℂ), hcol, hDe, if_pos rfl, hk]; simp
      have hx := hz colX hinX
      have hy := hz colY hinY
      have hx' : (fun j => Xp j k) = 0 := by
        have := congrArg WithLp.ofLp hx; simpa [hcolX] using this
      have hy' : (fun j => Yp j k) = 0 := by
        have := congrArg WithLp.ofLp hy; simpa [hcolY] using this
      rw [hx', hy', Matrix.mulVec_zero]
    · have hpos : 0 < lam k := lt_of_le_of_ne (hl0 k) (Ne.symm hk)
      have hs : ((Real.sqrt (lam k) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
      have hcol : ∀ (Z : Matrix e d ℂ) (C : OrthonormalBasis e ℂ (EuclideanSpace ℂ e)),
          C (ι ⟨k, hk⟩) = (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (fun j => Z j k) →
          (fun j => Z j k) = ((Real.sqrt (lam k) : ℝ) : ℂ) • WithLp.ofLp (C (ι ⟨k, hk⟩)) := by
        intro Z C hC
        rw [hC]
        funext j
        simp only [WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne']
        simp
      have hX := hcol Xp A (by rw [hA ⟨k, hk⟩])
      have hY := hcol Yp B (by rw [hB ⟨k, hk⟩])
      rw [hX, hY, Matrix.mulVec_smul, hM, ← Matrix.mulVec_mulVec, star_obMat_mulVec,
        obMat_mulVec_single]
  have hXM : Xp = M * Yp := by
    ext i k
    have := congrFun (hcols k) i
    rw [this, Matrix.mul_apply]
    rfl
  have hXh : Xᴴ = M * Yᴴ := by
    calc Xᴴ = Xᴴ * P * star P := by rw [Matrix.mul_assoc, hP2, Matrix.mul_one]
      _ = Xp * star P := rfl
      _ = M * Yp * star P := by rw [hXM]
      _ = M * Yᴴ := by
          rw [hYp, Matrix.mul_assoc M (Yᴴ * P) (star P), Matrix.mul_assoc Yᴴ P (star P), hP2,
            Matrix.mul_one]
  refine ⟨obMat B * star (obMat A), ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    rw [star_mul, star_star]
    rw [show obMat A * star (obMat B) * (obMat B * star (obMat A)) =
        obMat A * (star (obMat B) * obMat B) * star (obMat A) by simp only [Matrix.mul_assoc]]
    rw [obMat_star_mul, Matrix.mul_one, obMat_mul_star]
  · calc X = (Xᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose X).symm
      _ = (M * Yᴴ)ᴴ := by rw [hXh]
      _ = Y * Mᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = Y * (obMat B * star (obMat A)) := by
          rw [hM, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
            ← Matrix.star_eq_conjTranspose, star_star]

lemma not_mem_ancT_ones (m n : ℕ) (hnm : n ≤ m) (x : Bits m) (hx : x ∉ ancT m n) :
    ∀ i : Fin m, (i : ℕ) < m - n → x i = true := by
  intro i hi
  by_contra hxi
  have hxi' : x i = false := by simpa using hxi
  apply hx
  simp only [ancT, lowCoords, Set.mem_ofPred_eq]
  unfold bval
  have htot : ∑ j : Fin m, 2 ^ (m - 1 - (j : ℕ)) = 2 ^ m - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ (m - 1 - j)) m, geom_sum_two m m le_rfl]
    simp
  have hle : ∑ j : Fin m, (if x j then 2 ^ (m - 1 - (j : ℕ)) else 0) + 2 ^ (m - 1 - (i : ℕ)) ≤
      ∑ j : Fin m, 2 ^ (m - 1 - (j : ℕ)) := by
    have h1 : ∑ j : Fin m, (if x j then 2 ^ (m - 1 - (j : ℕ)) else 0) =
        ∑ j ∈ Finset.univ.erase i, (if x j then 2 ^ (m - 1 - (j : ℕ)) else 0) :=
      (Finset.sum_erase _ (by simp [hxi'])).symm
    have h2 : ∑ j : Fin m, 2 ^ (m - 1 - (j : ℕ)) =
        2 ^ (m - 1 - (i : ℕ)) + ∑ j ∈ Finset.univ.erase i, 2 ^ (m - 1 - (j : ℕ)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have h3 : ∑ j ∈ Finset.univ.erase i, (if x j then 2 ^ (m - 1 - (j : ℕ)) else 0) ≤
        ∑ j ∈ Finset.univ.erase i, 2 ^ (m - 1 - (j : ℕ)) :=
      Finset.sum_le_sum (fun j _ => by split_ifs <;> simp)
    omega
  have hpow : 2 ^ n ≤ 2 ^ (m - 1 - (i : ℕ)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hm : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm
  omega

lemma kronIdU_mul {a : ℕ} (b : ℕ) (U₁ U₂ : UGrp (Bits a)) :
    kronIdU b (U₁ * U₂) = kronIdU b U₁ * kronIdU b U₂ := by
  apply Subtype.ext
  show kronBits ((U₁ * U₂ : UGrp (Bits a)) : QOp a) (1 : QOp b) =
    kronBits (U₁ : QOp a) (1 : QOp b) * kronBits (U₂ : QOp a) (1 : QOp b)
  simp only [kronBits, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

lemma kronIdU_continuous {a : ℕ} (b : ℕ) : Continuous (kronIdU (a := a) b) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [kronBits, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  exact (continuous_subtype_val.matrix_elem _ _).mul continuous_const

/-! ### Any two elements of `U(2^m)|_Φ` are related by `U ⊗ I` and a coordinate unitary -/

lemma ancOnes_unit (r n n' : ℕ) (hnm : n ≤ r + n') (b b' : Bits n) (z z' : Bits (r + n')) :
    ancOnes (r + n') (fun c c' : Bits n => if c = b ∧ c' = b' then (1 : ℂ) else 0) z z' =
      if z = joinLast n (fun _ => true) b ∧ z' = joinLast n (fun _ => true) b' then 1 else 0 := by
  have key : ∀ (w : Bits (r + n')) (c : Bits n),
      ((∀ i : Fin (r + n'), (i : ℕ) < r + n' - n → w i = true) ∧ lastBits n w = c) ↔
        w = joinLast n (fun _ => true) c := by
    intro w c
    rw [ancCond_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← joinLast_fst_last hnm w, h1, h2]
    · rintro rfl
      exact ⟨fst_joinLast _ _, last_joinLast hnm _ _⟩
  simp only [ancOnes]
  by_cases hz : (∀ i : Fin (r + n'), (i : ℕ) < r + n' - n → z i = true) ∧
      (∀ i : Fin (r + n'), (i : ℕ) < r + n' - n → z' i = true)
  · rw [if_pos hz]
    have e1 := key z b
    have e2 := key z' b'
    by_cases hb : lastBits n z = b ∧ lastBits n z' = b'
    · rw [if_pos hb, if_pos ⟨e1.1 ⟨hz.1, hb.1⟩, e2.1 ⟨hz.2, hb.2⟩⟩]
    · rw [if_neg hb, if_neg]
      rintro ⟨h1, h2⟩
      exact hb ⟨(e1.2 h1).2, (e2.2 h2).2⟩
  · rw [if_neg hz, if_neg]
    rintro ⟨h1, h2⟩
    exact hz ⟨((key z b).2 h1).1, ((key z' b').2 h2).1⟩

lemma gram_of_ext (r n n' : ℕ) (hnm : n ≤ r + n') (Φ : Superop (Bits n) (Bits n'))
    (W : UGrp (Bits (r + n'))) (hW : W ∈ extSet r n n' Φ) (v v' : Bits n') (b b' : Bits n) :
    ∑ a : Bits r, (W : QOp (r + n')) ((splitBits r n').symm (a, v)) (joinLast n (fun _ => true) b) *
      star ((W : QOp (r + n')) ((splitBits r n').symm (a, v')) (joinLast n (fun _ => true) b')) =
      Φ (fun c c' : Bits n => if c = b ∧ c' = b' then (1 : ℂ) else 0) v v' := by
  rw [← hW (fun c c' : Bits n => if c = b ∧ c' = b' then (1 : ℂ) else 0)]
  unfold extMap
  rw [ptrace_split]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (joinLast n (fun _ => true) b')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (joinLast n (fun _ => true) b)]
    · rw [ancOnes_unit r n n' hnm, if_pos ⟨rfl, rfl⟩, mul_one, Matrix.conjTranspose_apply]
    · intro z _ hz
      rw [ancOnes_unit r n n' hnm, if_neg (fun h => hz h.1), mul_zero]
    · simp
  · intro z' _ hz'
    rw [Matrix.mul_apply]
    have : ∑ z, (W : QOp (r + n')) ((splitBits r n').symm (a, v)) z *
        ancOnes (r + n') (fun c c' : Bits n => if c = b ∧ c' = b' then (1 : ℂ) else 0) z z' = 0 := by
      apply Finset.sum_eq_zero; intro z _
      rw [ancOnes_unit r n n' hnm, if_neg (fun h => hz' h.2), mul_zero]
    rw [this, zero_mul]
  · simp

lemma transitivity (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (V V₀ : UGrp (Bits (r + n'))) (hV : V ∈ extSet r n n' Φ) (hV₀ : V₀ ∈ extSet r n n' Φ) :
    ∃ U₀ : UGrp (Bits r), ∃ U₀' : UGrp (Bits (r + n')),
      IsCoordUnitary (ancT (r + n') n) U₀' ∧ V = kronIdU n' U₀ * V₀ * U₀' := by
  have hnm : n ≤ r + n' := by omega
  set X : Matrix (Bits n' × Bits n) (Bits r) ℂ := fun p a =>
    (V : QOp (r + n')) ((splitBits r n').symm (a, p.1)) (joinLast n (fun _ => true) p.2) with hX
  set Y : Matrix (Bits n' × Bits n) (Bits r) ℂ := fun p a =>
    (V₀ : QOp (r + n')) ((splitBits r n').symm (a, p.1)) (joinLast n (fun _ => true) p.2) with hY
  have hXY : X * Xᴴ = Y * Yᴴ := by
    ext ⟨v, b⟩ ⟨v', b'⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    have e1 := gram_of_ext r n n' hnm Φ V hV v v' b b'
    have e2 := gram_of_ext r n n' hnm Φ V₀ hV₀ v v' b b'
    exact e1.trans e2.symm
  obtain ⟨Ue, hUe, hXYU⟩ := exists_unitary_of_gram X Y hXY
  have hUe1 : Ue * star Ue = 1 := (Matrix.mem_unitaryGroup_iff).1 hUe
  have hU₀mem : Ueᵀ ∈ Matrix.unitaryGroup (Bits r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := congrFun (congrFun hUe1 j) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    have e : ∑ k, (star Ueᵀ) i k * Ueᵀ k j = ∑ k, Ue j k * (star Ue) k i := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Matrix.star_apply, Matrix.transpose_apply]
      ring
    rw [e, this]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij]
  set U₀ : UGrp (Bits r) := ⟨Ueᵀ, hU₀mem⟩ with hU₀
  set W := kronIdU n' U₀ * V₀ with hW
  have hcolW : ∀ b y, (W : QOp (r + n')) y (joinLast n (fun _ => true) b) =
      (V : QOp (r + n')) y (joinLast n (fun _ => true) b) := by
    intro b y
    obtain ⟨⟨a, v⟩, rfl⟩ : ∃ p, (splitBits r n').symm p = y :=
      ⟨splitBits r n' y, Equiv.symm_apply_apply _ _⟩
    have hXe := congrFun (congrFun hXYU (v, b)) a
    simp only [hX, hY, Matrix.mul_apply] at hXe
    rw [hXe]
    show (kronBits (Ueᵀ) (1 : QOp n') * (V₀ : QOp (r + n'))) _ _ = _
    rw [Matrix.mul_apply, sum_split r n']
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.sum_eq_single v]
    · rw [kron_entry, Matrix.transpose_apply, Matrix.one_apply, if_pos rfl, mul_one, mul_comm]
    · intro v' _ hv'
      rw [kron_entry, Matrix.one_apply, if_neg (Ne.symm hv'), mul_zero, zero_mul]
    · simp
  refine ⟨U₀, W⁻¹ * V, ?_, ?_⟩
  · intro x hx
    have hxS := not_mem_ancT_ones _ _ hnm x hx
    have hxeq : x = joinLast n (fun _ => true) (lastBits n x) := by
      conv_lhs => rw [← joinLast_fst_last hnm x]
      rw [(ancCond_iff x).1 hxS]
    have hVk : (V : QOp (r + n')) *ᵥ ket x = (W : QOp (r + n')) *ᵥ ket x := by
      funext y
      simp only [Matrix.mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [hxeq, hcolW]
    have hWinv : ((W⁻¹ : UGrp (Bits (r + n'))) : QOp (r + n')) * (W : QOp (r + n')) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
    show ((W⁻¹ * V : UGrp (Bits (r + n'))) : QOp (r + n')) *ᵥ ket x = ket x
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hVk, Matrix.mulVec_mulVec, hWinv, Matrix.one_mulVec]
  · rw [mul_inv_cancel_left]


theorem remark2 (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (V : UGrp (Bits (r + n'))) (hV : V ∈ extSet r n n' Φ) :
    ((haarU (Bits r)).prod (haarOn (ancT (r + n') n))).map (fV V) = muUnif r n n' Φ := by
  have h₀ : (extSet r n n' Φ).Nonempty := ⟨V, hV⟩
  unfold muUnif
  rw [dif_pos h₀]
  have hV₀ : h₀.some ∈ extSet r n n' Φ := h₀.some_mem
  obtain ⟨U₀, U₀', hU₀', hVeq⟩ := transitivity r n n' h Φ V h₀.some hV hV₀
  obtain ⟨W₀, hW₀⟩ := coord_eq_embedU _ U₀' hU₀'
  have hfV : fV V = fV h₀.some ∘ Prod.map (· * U₀) (U₀' * ·) := by
    funext p
    simp only [fV, Function.comp_apply, Prod.map_fst, Prod.map_snd]
    rw [hVeq, kronIdU_mul]
    simp only [mul_assoc]
  have hcont : Continuous (fV h₀.some) := by
    unfold fV
    exact (((kronIdU_continuous n').comp continuous_fst).mul continuous_const).mul continuous_snd
  have hm1 : Measurable (· * U₀ : UGrp (Bits r) → UGrp (Bits r)) := (continuous_mul_const U₀).measurable
  have hm2 : Measurable (U₀' * · : UGrp (Bits (r + n')) → UGrp (Bits (r + n'))) :=
    (continuous_const_mul U₀').measurable
  haveI : IsFiniteMeasure (haarOn (ancT (r + n') n)) := by unfold haarOn; infer_instance
  rw [hfV, ← Measure.map_map hcont.measurable (hm1.prodMap hm2),
    ← Measure.map_prod_map _ _ hm1 hm2, haarU_map_mul_right, ← hW₀, haarOn_map_mul_left]

/-! ### Lemma 4.9 -/

lemma extMap_continuous (m n n' : ℕ) (ρ : QOp n) :
    Continuous fun V : UGrp (Bits m) => extMap m n n' (V : QOp m) ρ := by
  unfold extMap ptraceLast
  refine continuous_pi fun v => continuous_pi fun v' => ?_
  refine continuous_finset_sum _ fun u _ => ?_
  exact ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_conjTranspose).matrix_elem _ _

lemma extSet_closed (r n n' : ℕ) (Φ : Superop (Bits n) (Bits n')) :
    IsClosed (extSet r n n' Φ) := by
  have : extSet r n n' Φ = ⋂ ρ, {V : UGrp (Bits (r + n')) | extMap (r + n') n n' (V : QOp _) ρ = Φ ρ} := by
    ext V; simp [extSet]
  rw [this]
  exact isClosed_iInter fun ρ => isClosed_eq (extMap_continuous _ _ _ ρ) continuous_const

lemma kronIdU_one {a : ℕ} (b : ℕ) : kronIdU (a := a) b 1 = 1 := by
  apply Subtype.ext
  show kronBits ((1 : UGrp (Bits a)) : QOp a) (1 : QOp b) = 1
  simp only [kronBits, Matrix.reindex_apply, OneMemClass.coe_one, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

lemma coord_inv {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) (U : UGrp ι)
    (hU : IsCoordUnitary T U) : IsCoordUnitary T U⁻¹ := by
  intro x hx
  have h := hU x hx
  have h1 : ((U⁻¹ : UGrp ι) : Op ι) * (U : Op ι) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  calc ((U⁻¹ : UGrp ι) : Op ι) *ᵥ ket x = ((U⁻¹ : UGrp ι) : Op ι) *ᵥ ((U : Op ι) *ᵥ ket x) := by rw [h]
    _ = ket x := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

lemma embedU_coord {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (W : UGrp T) : IsCoordUnitary T (embedU T W) := by
  intro x hx
  funext y
  show (blockMat T (W : Matrix T T ℂ) *ᵥ ket x) y = ket x y
  simp only [Matrix.mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  by_cases hy : y ∈ T
  · simp [blockMat, Matrix.reindex_apply, hy, hx]
    intro h; exact hx (h ▸ hy)
  · simp [blockMat, Matrix.reindex_apply, hy, hx, Matrix.one_apply]

lemma haarOn_map_mul_right {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (W : UGrp T) : (haarOn T).map (· * embedU T W) = haarOn T := by
  unfold haarOn
  rw [Measure.map_map (continuous_mul_const _).measurable (embedU_continuous T).measurable]
  have : ((· * embedU T W) ∘ embedU T : UGrp T → UGrp ι) = embedU T ∘ (· * W) :=
    funext (fun x => (embedU_mul T x W).symm)
  rw [this, ← Measure.map_map (embedU_continuous T).measurable (continuous_mul_const W).measurable,
    haarU_map_mul_right]

lemma unif_shift (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n')) (hΦ : IsCPTP Φ)
    (μ : Measure (extSet r n n' Φ)) (hμ : IsUnifExt μ) (B : Set (UGrp (Bits (r + n'))))
    (hB : MeasurableSet B) (U : UGrp (Bits r)) (W : UGrp (ancT (r + n') n)) :
    μ (Subtype.val ⁻¹' B) = μ {V | fV V.1 (U, embedU (ancT (r + n') n) W) ∈ B} := by
  set U' := embedU (ancT (r + n') n) W with hU'def
  have hU' : IsCoordUnitary (ancT (r + n') n) U' := embedU_coord _ W
  have hcl := lemma48 r n n' h Φ hΦ
  set A' : Set (extSet r n n' Φ) := {V | fV V.1 (U, U') ∈ B} with hA'
  have hA'meas : MeasurableSet A' := by
    have hc : Continuous fun V : extSet r n n' Φ => fV V.1 (U, U') := by
      unfold fV
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    exact hc.measurable hB
  set A₁ : Set (extSet r n n' Φ) := {W₁ | kronIdU n' U * W₁.1 ∈ B} with hA₁def
  have hA₁meas : MeasurableSet A₁ := by
    have hc : Continuous fun W₁ : extSet r n n' Φ => kronIdU n' U * W₁.1 :=
      continuous_const.mul continuous_subtype_val
    exact hc.measurable hB
  have hA₁ : rightTr U' A' = A₁ := by
    ext W₁
    constructor
    · rintro ⟨V, hV, hW₁⟩
      show kronIdU n' U * W₁.1 ∈ B
      rw [hW₁, ← mul_assoc]
      exact hV
    · intro hW₁
      refine ⟨⟨W₁.1 * U'⁻¹, hcl.2.2 W₁.1 W₁.2 U'⁻¹ (coord_inv _ U' hU')⟩, ?_, ?_⟩
      · show fV (W₁.1 * U'⁻¹) (U, U') ∈ B
        simp only [fV]
        rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
        exact hW₁
      · show W₁.1 = W₁.1 * U'⁻¹ * U'
        rw [mul_assoc, inv_mul_cancel, mul_one]
  have hL : leftTr U A₁ = Subtype.val ⁻¹' B := by
    ext W₂
    constructor
    · rintro ⟨V, hV, hW₂⟩
      show W₂.1 ∈ B
      rw [hW₂]; exact hV
    · intro hW₂
      have hKK : kronIdU n' U * (kronIdU n' U⁻¹ * W₂.1) = W₂.1 := by
        rw [← mul_assoc, ← kronIdU_mul, mul_inv_cancel, kronIdU_one, one_mul]
      refine ⟨⟨kronIdU n' U⁻¹ * W₂.1, hcl.2.1 W₂.1 W₂.2 U⁻¹⟩, ?_, ?_⟩
      · show kronIdU n' U * (kronIdU n' U⁻¹ * W₂.1) ∈ B
        rw [hKK]; exact hW₂
      · show W₂.1 = kronIdU n' U * (kronIdU n' U⁻¹ * W₂.1)
        rw [hKK]
  calc μ (Subtype.val ⁻¹' B) = μ (leftTr U A₁) := by rw [hL]
    _ = μ A₁ := (hμ.2 A₁ hA₁meas U U' hU').1
    _ = μ (rightTr U' A') := by rw [hA₁]
    _ = μ A' := (hμ.2 A' hA'meas U U' hU').2

lemma haarOn_prod_eq (r n n' : ℕ) :
    (haarU (Bits r)).prod (haarOn (ancT (r + n') n)) =
      ((haarU (Bits r)).prod (haarU (ancT (r + n') n))).map
        (Prod.map id (embedU (ancT (r + n') n))) := by
  unfold haarOn
  rw [← Measure.map_prod_map _ _ measurable_id (embedU_continuous _).measurable, Measure.map_id]

lemma unif_map (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n')) (hΦ : IsCPTP Φ)
    (μ : Measure (extSet r n n' Φ)) (hμ : IsUnifExt μ) :
    μ.map Subtype.val = muUnif r n n' Φ := by
  haveI := hμ.1
  ext B hB
  rw [Measure.map_apply measurable_subtype_coe hB]
  set T := ancT (r + n') n with hT
  set ν' := (haarU (Bits r)).prod (haarU T) with hν'
  set F : extSet r n n' Φ × (UGrp (Bits r) × UGrp T) → UGrp (Bits (r + n')) :=
    fun x => fV x.1.1 (x.2.1, embedU T x.2.2) with hFdef
  have hF : Measurable F := by
    have hc : Continuous F := by
      simp only [hFdef, fV]
      exact (((kronIdU_continuous n').comp (continuous_fst.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst)).mul
        ((embedU_continuous T).comp (continuous_snd.comp continuous_snd))
    exact hc.measurable
  set S := F ⁻¹' B with hS
  have hSm : MeasurableSet S := hF hB
  have h1 := Measure.prod_apply (μ := μ) (ν := ν') hSm
  have h2 := Measure.prod_apply_symm (μ := μ) (ν := ν') hSm
  have hsec : ∀ V : extSet r n n' Φ, ν' (Prod.mk V ⁻¹' S) = muUnif r n n' Φ B := by
    intro V
    have hr := remark2 r n n' h Φ V.1 V.2
    have hfm : Measurable (fV V.1) := by
      have hc : Continuous (fV V.1) := by
        unfold fV
        exact (((kronIdU_continuous n').comp continuous_fst).mul continuous_const).mul continuous_snd
      exact hc.measurable
    rw [← hr, Measure.map_apply hfm hB, haarOn_prod_eq,
      Measure.map_apply (measurable_id.prodMap (embedU_continuous _).measurable) (hfm hB)]
    rfl
  have hsec2 : ∀ q : UGrp (Bits r) × UGrp T,
      μ ((fun V => (V, q)) ⁻¹' S) = μ (Subtype.val ⁻¹' B) := by
    intro q
    rw [unif_shift r n n' h Φ hΦ μ hμ B hB q.1 q.2]
    rfl
  simp only [hsec, hsec2, lintegral_const, measure_univ, mul_one] at h1 h2
  rw [← h2, h1]

lemma embedU_one {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)] :
    embedU T 1 = 1 := by
  apply Subtype.ext
  show blockMat T ((1 : UGrp T) : Matrix T T ℂ) = 1
  simp only [blockMat, OneMemClass.coe_one, Matrix.fromBlocks_one, Matrix.reindex_apply]
  exact Matrix.submatrix_one_equiv _

lemma embedU_inv {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set ι) [DecidablePred (· ∈ T)]
    (W : UGrp T) : embedU T W⁻¹ = (embedU T W)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← embedU_mul, inv_mul_cancel, embedU_one]

lemma exists_unif (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n')) (hΦ : IsCPTP Φ) :
    ∃ μ : Measure (extSet r n n' Φ), IsUnifExt μ := by
  have hcl := lemma48 r n n' h Φ hΦ
  obtain ⟨V₀, hV₀⟩ := hcl.1
  set T := ancT (r + n') n with hT
  set ν' := (haarU (Bits r)).prod (haarU T) with hν'
  have hmem : ∀ q : UGrp (Bits r) × UGrp T, fV V₀ (q.1, embedU T q.2) ∈ extSet r n n' Φ :=
    fun q => hcl.2.2 _ (hcl.2.1 V₀ hV₀ q.1) _ (embedU_coord T q.2)
  set ψ : UGrp (Bits r) × UGrp T → extSet r n n' Φ := fun q => ⟨fV V₀ (q.1, embedU T q.2), hmem q⟩
    with hψ
  have hψc : Continuous ψ := by
    apply Continuous.subtype_mk
    simp only [fV]
    exact (((kronIdU_continuous n').comp continuous_fst).mul continuous_const).mul
      ((embedU_continuous T).comp continuous_snd)
  refine ⟨ν'.map ψ, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hψc.measurable.aemeasurable
  · intro A hA U U' hU'
    obtain ⟨W', hW'⟩ := coord_eq_embedU _ U' hU'
    -- measurability of the translates
    have hLset : leftTr U A = (fun W : extSet r n n' Φ =>
        (⟨kronIdU n' U⁻¹ * W.1, hcl.2.1 W.1 W.2 U⁻¹⟩ : extSet r n n' Φ)) ⁻¹' A := by
      ext W
      constructor
      · rintro ⟨V, hV, hW⟩
        show (⟨kronIdU n' U⁻¹ * W.1, _⟩ : extSet r n n' Φ) ∈ A
        have : (⟨kronIdU n' U⁻¹ * W.1, hcl.2.1 W.1 W.2 U⁻¹⟩ : extSet r n n' Φ) = V := by
          apply Subtype.ext
          show kronIdU n' U⁻¹ * W.1 = V.1
          rw [hW, ← mul_assoc, ← kronIdU_mul, inv_mul_cancel, kronIdU_one, one_mul]
        rw [this]; exact hV
      · intro hW
        refine ⟨_, hW, ?_⟩
        show W.1 = kronIdU n' U * (kronIdU n' U⁻¹ * W.1)
        rw [← mul_assoc, ← kronIdU_mul, mul_inv_cancel, kronIdU_one, one_mul]
    have hRset : rightTr U' A = (fun W : extSet r n n' Φ =>
        (⟨W.1 * U'⁻¹, hcl.2.2 W.1 W.2 U'⁻¹ (coord_inv _ U' hU')⟩ : extSet r n n' Φ)) ⁻¹' A := by
      ext W
      constructor
      · rintro ⟨V, hV, hW⟩
        show (⟨W.1 * U'⁻¹, _⟩ : extSet r n n' Φ) ∈ A
        have : (⟨W.1 * U'⁻¹, hcl.2.2 W.1 W.2 U'⁻¹ (coord_inv _ U' hU')⟩ : extSet r n n' Φ) = V := by
          apply Subtype.ext
          show W.1 * U'⁻¹ = V.1
          rw [hW, mul_assoc, mul_inv_cancel, mul_one]
        rw [this]; exact hV
      · intro hW
        refine ⟨_, hW, ?_⟩
        show W.1 = W.1 * U'⁻¹ * U'
        rw [mul_assoc, inv_mul_cancel, mul_one]
    have hLm : MeasurableSet (leftTr U A) := by
      rw [hLset]
      have hc : Continuous fun W : extSet r n n' Φ =>
          (⟨kronIdU n' U⁻¹ * W.1, hcl.2.1 W.1 W.2 U⁻¹⟩ : extSet r n n' Φ) :=
        Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
      exact hc.measurable hA
    have hRm : MeasurableSet (rightTr U' A) := by
      rw [hRset]
      have hc : Continuous fun W : extSet r n n' Φ =>
          (⟨W.1 * U'⁻¹, hcl.2.2 W.1 W.2 U'⁻¹ (coord_inv _ U' hU')⟩ : extSet r n n' Φ) :=
        Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
      exact hc.measurable hA
    have hm1 : Measurable (Prod.map (U⁻¹ * ·) id : UGrp (Bits r) × UGrp T → UGrp (Bits r) × UGrp T) :=
      (continuous_const_mul _).measurable.prodMap measurable_id
    have hm2 : Measurable (Prod.map id (· * W'⁻¹) : UGrp (Bits r) × UGrp T → UGrp (Bits r) × UGrp T) :=
      measurable_id.prodMap (continuous_mul_const _).measurable
    have hν1 : ν'.map (Prod.map (U⁻¹ * ·) id) = ν' := by
      rw [hν', ← Measure.map_prod_map _ _ (continuous_const_mul _).measurable measurable_id,
        Measure.map_id]
      unfold haarU
      rw [MeasureTheory.map_mul_left_eq_self]
    have hν2 : ν'.map (Prod.map id (· * W'⁻¹)) = ν' := by
      rw [hν', ← Measure.map_prod_map _ _ measurable_id (continuous_mul_const _).measurable,
        Measure.map_id, haarU_map_mul_right]
    constructor
    · rw [Measure.map_apply hψc.measurable hLm, Measure.map_apply hψc.measurable hA]
      have hpre : ψ ⁻¹' leftTr U A = Prod.map (U⁻¹ * ·) id ⁻¹' (ψ ⁻¹' A) := by
        rw [hLset]
        ext q
        simp only [Set.mem_preimage, Prod.map_fst, Prod.map_snd, id]
        have : (⟨kronIdU n' U⁻¹ * (ψ q).1, hcl.2.1 (ψ q).1 (ψ q).2 U⁻¹⟩ : extSet r n n' Φ) =
            ψ (Prod.map (U⁻¹ * ·) id q) := by
          apply Subtype.ext
          simp only [hψ, fV, Prod.map_fst, Prod.map_snd, id]
          rw [kronIdU_mul, mul_assoc, mul_assoc, mul_assoc]
        rw [this]
      rw [hpre, ← Measure.map_apply hm1 (hψc.measurable hA), hν1]
    · rw [Measure.map_apply hψc.measurable hRm, Measure.map_apply hψc.measurable hA]
      have hpre : ψ ⁻¹' rightTr U' A = Prod.map id (· * W'⁻¹) ⁻¹' (ψ ⁻¹' A) := by
        rw [hRset]
        ext q
        simp only [Set.mem_preimage]
        have : (⟨(ψ q).1 * U'⁻¹, hcl.2.2 (ψ q).1 (ψ q).2 U'⁻¹ (coord_inv _ U' hU')⟩ :
            extSet r n n' Φ) = ψ (Prod.map id (· * W'⁻¹) q) := by
          apply Subtype.ext
          simp only [hψ, fV, Prod.map_fst, Prod.map_snd, id]
          rw [embedU_mul, embedU_inv, hW', mul_assoc]
        rw [this]
      rw [hpre, ← Measure.map_apply hm2 (hψc.measurable hA), hν2]

end L49Aux

open L49Aux

theorem solution (r n n' : ℕ) (h : n + n' ≤ r) (Φ : Superop (Bits n) (Bits n'))
    (hΦ : IsCPTP Φ) :
    (∃! μ : Measure (extSet r n n' Φ), IsUnifExt μ) ∧
    ∀ μ : Measure (extSet r n n' Φ), IsUnifExt μ → μ.map Subtype.val = muUnif r n n' Φ := by
  refine ⟨?_, fun μ hμ => unif_map r n n' h Φ hΦ μ hμ⟩
  obtain ⟨μ₀, hμ₀⟩ := exists_unif r n n' h Φ hΦ
  refine ⟨μ₀, hμ₀, fun μ hμ => ?_⟩
  have hme := MeasurableEmbedding.subtype_coe (extSet_closed r n n' Φ).measurableSet
  rw [← hme.comap_map μ, ← hme.comap_map μ₀, unif_map r n n' h Φ hΦ μ hμ,
    unif_map r n n' h Φ hΦ μ₀ hμ₀]
