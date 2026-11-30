-- Prove2me | solution 1 for CommutativeRankNC.Approximation.claim_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:28:23.277066+00:00
-- url     : https://prove2.me/submissions/b661cadd-cc2d-408b-be1c-0ed7983cd0c3

import Theorems.hex_08.hex_57.Thm_CommutativeRankNC_Approximation_claim_4_3
import Definitions.hex_d4.hex_6e.Def_CommutativeRankNC_Approximation_Schur
import Mathlib
open Matrix PowerSeries
noncomputable section
namespace CommutativeRankNC.Approximation
section JK
variable {F : Type*} [Field F]
def scJ {s : ℕ} (k : ℕ) (H : Matrix (Fin s) (Fin s) F⟦X⟧) :
    Matrix (Fin k × Fin s) (Fin k × Fin s) F :=
  fun u v => if v.1 ≤ u.1 then coeff (u.1.val - v.1.val) (H u.2 v.2) else 0
lemma sc_sum_window (k u w : ℕ) (hu : u < k) (hw : w ≤ u) (g : ℕ → F) :
    ∑ a ∈ Finset.range k, (if w ≤ a ∧ a ≤ u then g (a - w) else 0)
      = ∑ j ∈ Finset.range (u - w + 1), g j := by
  have hk : k = w + (u - w + 1) + (k - u - 1) := by omega
  rw [hk, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range w, (if w ≤ x ∧ x ≤ u then g (x - w) else 0) = 0 :=
    Finset.sum_eq_zero (fun x hx => by
      simp only [Finset.mem_range] at hx; rw [if_neg (by omega)])
  have h3 : ∑ x ∈ Finset.range (k - u - 1),
      (if w ≤ w + (u - w + 1) + x ∧ w + (u - w + 1) + x ≤ u
        then g (w + (u - w + 1) + x - w) else 0) = 0 :=
    Finset.sum_eq_zero (fun x hx => by rw [if_neg (by omega)])
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  simp only [Finset.mem_range] at hx
  rw [if_pos (by omega)]; congr 1; omega
lemma scJ_mul {s : ℕ} (k : ℕ) (H G : Matrix (Fin s) (Fin s) F⟦X⟧) :
    scJ k H * scJ k G = scJ k (H * G) := by
  ext u w
  simp only [scJ, mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  by_cases hwu : w.1 ≤ u.1
  · rw [if_pos hwu, map_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have key : ∀ (n : ℕ) (p q : F⟦X⟧), coeff n (p * q) =
        ∑ j ∈ Finset.range (n + 1), coeff (n - j) p * coeff j q := by
      intro n p q
      rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff j p * coeff i q) n
    rw [key]
    have := sc_sum_window (F := F) k u.1.val w.1.val u.1.isLt hwu
      (fun j => coeff (u.1.val - w.1.val - j) (H u.2 b) * coeff j (G b w.2))
    rw [← this, ← Fin.sum_univ_eq_sum_range
      (fun a => if w.1.val ≤ a ∧ a ≤ u.1.val then
        coeff (u.1.val - w.1.val - (a - w.1.val)) (H u.2 b) * coeff (a - w.1.val) (G b w.2)
        else 0)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h1 : a ≤ u.1
    · by_cases h2 : w.1 ≤ a
      · rw [if_pos h1, if_pos h2, if_pos ⟨h2, h1⟩]
        have h1' : a.val ≤ u.1.val := h1
        have h2' : w.1.val ≤ a.val := h2
        rw [show (u.1.val - w.1.val - (a.val - w.1.val)) = u.1.val - a.val by omega]
      · rw [if_neg h2, mul_zero, if_neg (fun h => h2 h.1)]
    · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.2)]
  · rw [if_neg hwu]
    refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun a _ => ?_))
    by_cases h1 : a ≤ u.1
    · rw [if_pos h1, if_neg (fun h => hwu (le_trans h h1)), mul_zero]
    · rw [if_neg h1, zero_mul]
lemma scJ_one {s : ℕ} (k : ℕ) : scJ k (1 : Matrix (Fin s) (Fin s) F⟦X⟧) = 1 := by
  ext u v
  simp only [scJ, one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    by_cases hv : v.1 ≤ u.1
    · rw [if_pos hv]
      by_cases h2 : u.2 = v.2
      · rw [if_pos h2, PowerSeries.coeff_one, if_neg]
        intro h3; apply h; exact Prod.ext (Fin.ext (by omega)) h2
      · rw [if_neg h2, map_zero]
    · rw [if_neg hv]
lemma scJ_isUnit_det {s : ℕ} (k : ℕ) (U : (Matrix (Fin s) (Fin s) F⟦X⟧)ˣ) :
    IsUnit (scJ k (U : Matrix (Fin s) (Fin s) F⟦X⟧)).det := by
  refine IsUnit.of_mul_eq_one (scJ k (↑U⁻¹ : Matrix (Fin s) (Fin s) F⟦X⟧)).det ?_
  rw [← det_mul, scJ_mul, Units.mul_inv, scJ_one, det_one]
lemma scJ_rank_units {s : ℕ} (k : ℕ) (H : Matrix (Fin s) (Fin s) F⟦X⟧)
    (U V : (Matrix (Fin s) (Fin s) F⟦X⟧)ˣ) :
    (scJ k ((U : Matrix _ _ _) * H * (V : Matrix _ _ _))).rank = (scJ k H).rank := by
  rw [← scJ_mul, ← scJ_mul, rank_mul_eq_left_of_isUnit_det _ _ (scJ_isUnit_det k V),
    rank_mul_eq_right_of_isUnit_det _ _ (scJ_isUnit_det k U)]
def snfDiag (s d : ℕ) (ν : Fin d → ℕ) : Matrix (Fin s) (Fin s) F⟦X⟧ :=
  fun i j => if h : i = j ∧ i.val < d then X ^ (ν ⟨i.val, h.2⟩) else 0
lemma scJ_snf_upper {s : ℕ} (k d : ℕ) (ν : Fin d → ℕ) :
    (scJ k (snfDiag (F := F) s d ν)).rank ≤ k * d := by
  classical
  refine le_trans (rank_le_card_of_support_subset _
    (Finset.univ.filter (fun u : Fin k × Fin s => u.2.val < d)) ?_) ?_
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    by_contra h
    apply hu
    funext v
    simp only [Matrix.row, scJ, snfDiag, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd h2.2 h
    · simp
    · rfl
  · have : Finset.univ.filter (fun u : Fin k × Fin s => u.2.val < d) =
        (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ.filter (fun j : Fin s => j.val < d)) := by
      ext u; simp
    rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    apply Nat.mul_le_mul_left
    calc (Finset.univ.filter (fun j : Fin s => j.val < d)).card
        ≤ (Finset.range d).card := Finset.card_le_card_of_injOn (fun j => j.val)
          (fun j hj => by simp at hj; simp [hj]) (fun a _ b _ h => Fin.ext h)
      _ = d := Finset.card_range d
lemma scJ_snf_lower {s : ℕ} (k d : ℕ) (hd : d ≤ s) (ν : Fin d → ℕ) :
    (k : ℤ) * d - ∑ i, (ν i : ℤ) ≤ ((scJ k (snfDiag (F := F) s d ν)).rank : ℤ) := by
  classical
  let νs : Fin s → ℕ := fun j => if h : j.val < d then ν ⟨j.val, h⟩ else 0
  let S := {u : Fin k × Fin s // u.2.val < d ∧ νs u.2 ≤ u.1.val}
  let c : S → Fin k × Fin s := fun u => (⟨u.1.1.val - νs u.1.2, by omega⟩, u.1.2)
  have hsub : (scJ k (snfDiag (F := F) s d ν)).submatrix (fun u : S => u.1) c = 1 := by
    ext x y
    obtain ⟨⟨x1, x2⟩, hx1, hx2⟩ := x
    obtain ⟨⟨y1, y2⟩, hy1, hy2⟩ := y
    simp only [submatrix_apply, scJ, snfDiag, c, one_apply]
    simp only at hx1 hx2 hy1 hy2
    have hνx : νs x2 = ν ⟨x2.val, hx1⟩ := by simp [νs, hx1]
    by_cases hxy : x2 = y2
    · subst hxy
      by_cases h11 : x1 = y1
      · subst h11
        rw [if_pos (by show x1.val - νs x2 ≤ x1.val; omega), dif_pos ⟨rfl, hx1⟩, if_pos rfl]
        rw [PowerSeries.coeff_X_pow, if_pos (by rw [← hνx]; omega)]
      · have hne : (⟨(x1, x2), hx1, hx2⟩ : S) ≠ ⟨(y1, x2), hy1, hy2⟩ := by
          intro h; apply h11
          have := congrArg (fun z : S => z.1.1) h; simpa using this
        rw [if_neg hne]
        split_ifs with h1
        · rw [PowerSeries.coeff_X_pow, if_neg]
          intro h2; apply h11; apply Fin.ext
          have h1' : y1.val - νs x2 ≤ x1.val := h1
          rw [← hνx] at h2; omega
        · simp
        · rfl
    · have hne : (⟨(x1, x2), hx1, hx2⟩ : S) ≠ ⟨(y1, y2), hy1, hy2⟩ := by
        intro h; apply hxy
        have := congrArg (fun z : S => z.1.2) h; simpa using this
      rw [if_neg hne]
      split_ifs with h1 h2
      · exact absurd h2.1 hxy
      · simp
      · rfl
  have hrank : Fintype.card S ≤ (scJ k (snfDiag (F := F) s d ν)).rank := by
    have := rank_submatrix_le (scJ k (snfDiag (F := F) s d ν)) (fun u : S => u.1) c
    rw [hsub, rank_one] at this
    exact this
  have hinj : (∑ i : Fin d, (k - ν i)) ≤ Fintype.card S := by
    let f : (Σ i : Fin d, Fin (k - ν i)) → S := fun p =>
      ⟨(⟨ν p.1 + p.2.val, by have := p.2.isLt; omega⟩, ⟨p.1.val, by omega⟩),
        by simp [νs]⟩
    have hf : Function.Injective f := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have h1 := congrArg (fun z : S => z.1.1.val) h
      have h2 := congrArg (fun z : S => z.1.2.val) h
      simp only [f] at h1 h2
      have hi : i = i' := Fin.ext h2
      subst hi
      have hj : j = j' := Fin.ext (by omega)
      subst hj; rfl
    have := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_sigma] using this
  calc (k : ℤ) * d - ∑ i, (ν i : ℤ) = ∑ i : Fin d, ((k : ℤ) - ν i) := by
        rw [Finset.sum_sub_distrib]; simp [mul_comm]
    _ ≤ ∑ i : Fin d, ((k - ν i : ℕ) : ℤ) := Finset.sum_le_sum (fun i _ => by omega)
    _ = ((∑ i : Fin d, (k - ν i) : ℕ) : ℤ) := by push_cast [Nat.cast_sum]; rfl
    _ ≤ _ := by exact_mod_cast hinj.trans hrank
end JK
lemma sc_zero_eq_succ {s : ℕ} (x : Fin s) : ((0 : Fin (s+1)) = x.succ) ↔ False :=
  ⟨fun h => Fin.succ_ne_zero x h.symm, False.elim⟩
section BLK
variable {R : Type*} [CommRing R]
def scBlk {s : ℕ} (a : R) (M : Matrix (Fin s) (Fin s) R) : Matrix (Fin (s+1)) (Fin (s+1)) R :=
  Matrix.of fun i j => Fin.cases (Fin.cases a (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i
@[simp] lemma scBlk_zero_zero {s : ℕ} (a : R) (M : Matrix (Fin s) (Fin s) R) : scBlk a M 0 0 = a := rfl
@[simp] lemma scBlk_zero_succ {s : ℕ} (a : R) (M : Matrix (Fin s) (Fin s) R) (j : Fin s) :
    scBlk a M 0 j.succ = 0 := rfl
@[simp] lemma scBlk_succ_zero {s : ℕ} (a : R) (M : Matrix (Fin s) (Fin s) R) (i : Fin s) :
    scBlk a M i.succ 0 = 0 := rfl
@[simp] lemma scBlk_succ_succ {s : ℕ} (a : R) (M : Matrix (Fin s) (Fin s) R) (i j : Fin s) :
    scBlk a M i.succ j.succ = M i j := rfl
lemma scBlk_mul {s : ℕ} (a b : R) (M N : Matrix (Fin s) (Fin s) R) :
    scBlk a M * scBlk b N = scBlk (a * b) (M * N) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]
lemma scBlk_one {s : ℕ} : scBlk (1 : R) (1 : Matrix (Fin s) (Fin s) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, sc_zero_eq_succ]
def scBlkUnit {s : ℕ} (a : Rˣ) (M : (Matrix (Fin s) (Fin s) R)ˣ) :
    (Matrix (Fin (s+1)) (Fin (s+1)) R)ˣ :=
  ⟨scBlk (a : R) (M : Matrix _ _ _), scBlk (↑a⁻¹ : R) (↑M⁻¹ : Matrix _ _ _),
    by rw [scBlk_mul, Units.mul_inv, Units.mul_inv, scBlk_one],
    by rw [scBlk_mul, Units.inv_mul, Units.inv_mul, scBlk_one]⟩
end BLK
section SNF
variable {F : Type*} [Field F]
def scPerm {s : ℕ} (σ : Equiv.Perm (Fin s)) : (Matrix (Fin s) (Fin s) F⟦X⟧)ˣ :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix,
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl],
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]⟩
lemma sc_elim {s : ℕ} (G : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧) (u : (F⟦X⟧)ˣ)
    (hu : G 0 0 = u) :
    ∃ L R : (Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧)ˣ,
      (L : Matrix _ _ _) * G * (R : Matrix _ _ _) =
        scBlk (u : F⟦X⟧) (Matrix.of fun i j => G i.succ j.succ - G i.succ 0 * ↑u⁻¹ * G 0 j.succ) := by
  let Lm : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then - (G i 0 * ↑u⁻¹) else 0
  let Rm : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧ :=
    Matrix.of fun i j => if i = j then 1 else if i = 0 then - (↑u⁻¹ * G 0 j) else 0
  have hL : IsUnit Lm := by
    rw [Matrix.isUnit_iff_isUnit_det, det_of_isLowerTriangular]
    · simp [Lm]
    · intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      have hj : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij')
      simp [Lm, ne_of_lt hij', hj]
  have hR : IsUnit Rm := by
    rw [Matrix.isUnit_iff_isUnit_det, det_of_isUpperTriangular]
    · simp [Rm]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij')
      simp [Rm, (ne_of_lt hij').symm, hi]
  refine ⟨hL.unit, hR.unit, ?_⟩
  simp only [IsUnit.unit_spec]
  have hu' : (u : F⟦X⟧) * ↑u⁻¹ = 1 := Units.mul_inv u
  refine Matrix.ext fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [Lm, Rm, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, sc_zero_eq_succ, hu]
  · simp [Lm, Rm, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, sc_zero_eq_succ, hu]
  · simp [Lm, Rm, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, sc_zero_eq_succ, hu]
  · simp [Lm, Rm, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero, sc_zero_eq_succ, hu]
    ring
lemma sc_cons_mono {d : ℕ} (e : ℕ) (μ : Fin d → ℕ) (hμ : Monotone μ) :
    Monotone (Fin.cons e (fun i => e + μ i) : Fin (d+1) → ℕ) := by
  intro a b hab
  revert hab
  refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
  · intro _; exact le_rfl
  · intro _; simp
  · intro h; exact absurd h (by simp)
  · intro h; simp only [Fin.cons_succ]; exact Nat.add_le_add_left (hμ (Fin.succ_le_succ_iff.mp h)) e
theorem sc_snf_exists : ∀ (s : ℕ) (H : Matrix (Fin s) (Fin s) F⟦X⟧),
    ∃ (d : ℕ) (ν : Fin d → ℕ) (U V : (Matrix (Fin s) (Fin s) F⟦X⟧)ˣ),
      IsSmithDecomposition H ν U V := by
  intro s
  induction s with
  | zero =>
    intro H
    refine ⟨0, Fin.elim0, 1, 1, le_refl _, fun a => a.elim0, ?_⟩
    ext i; exact i.elim0
  | succ s ih =>
    intro H
    by_cases hH : H = 0
    · refine ⟨0, Fin.elim0, 1, 1, Nat.zero_le _, fun a => a.elim0, ?_⟩
      subst hH; rw [Units.val_one, Matrix.one_mul]
      funext i j
      show ((0 : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧) * (1 : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧)) i j = _
      rw [Matrix.zero_mul]; simp
    obtain ⟨p0, -, hp0⟩ := Finset.exists_min_image Finset.univ
      (fun p : Fin (s+1) × Fin (s+1) => (H p.1 p.2).order) Finset.univ_nonempty
    have hne : H p0.1 p0.2 ≠ 0 := by
      intro h0; apply hH; refine Matrix.ext fun i j => ?_
      have := hp0 (i, j) (Finset.mem_univ _)
      simp only [h0, order_zero, top_le_iff, order_eq_top] at this
      simpa using this
    set e := (H p0.1 p0.2).order.toNat with he
    have hdvd : ∀ i j, X ^ e ∣ H i j := by
      intro i j; rw [X_pow_dvd_iff]; intro m hm; apply coeff_of_lt_order
      calc (m : ℕ∞) < e := by exact_mod_cast hm
        _ = (H p0.1 p0.2).order := ENat.natCast_toNat (order_finite_iff_ne_zero.mpr hne).ne
        _ ≤ (H i j).order := hp0 (i, j) (Finset.mem_univ _)
    choose G hG using hdvd
    have hu0 : IsUnit (divXPowOrder (H p0.1 p0.2)) := by
      rw [isUnit_iff_constantCoeff]
      exact isUnit_iff_ne_zero.mpr (by rw [Ne, constantCoeff_divXPowOrder_eq_zero_iff]; exact hne)
    have hGp : G p0.1 p0.2 = divXPowOrder (H p0.1 p0.2) := by
      have h1 := hG p0.1 p0.2
      have h2 := X_pow_order_mul_divXPowOrder (f := H p0.1 p0.2)
      exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (h1.symm.trans h2.symm)
    let σ := Equiv.swap (0 : Fin (s+1)) p0.1
    let τ := Equiv.swap (0 : Fin (s+1)) p0.2
    let G1 := (Matrix.of G).submatrix σ τ
    have hG10 : G1 0 0 = (hu0.unit : F⟦X⟧) := by simp [G1, σ, τ, hGp]
    obtain ⟨L, R, hLR⟩ := sc_elim G1 hu0.unit hG10
    obtain ⟨d', μ, U', V', hd', hμ, hUV⟩ := ih (Matrix.of fun i j =>
      G1 i.succ j.succ - G1 i.succ 0 * ↑hu0.unit⁻¹ * G1 0 j.succ)
    refine ⟨d'+1, Fin.cons e (fun i => e + μ i), scBlkUnit hu0.unit⁻¹ U' * L * scPerm σ,
      scPerm τ.symm * R * scBlkUnit 1 V', by omega, sc_cons_mono e μ hμ, ?_⟩
    have hHG : H = (PowerSeries.X : F⟦X⟧) ^ e • Matrix.of G := by refine Matrix.ext fun i j => ?_; rw [hG i j]; rfl
    let Pσ : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧ := ↑(scPerm (F := F) σ)
    let Pτ : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧ := ↑(scPerm (F := F) τ.symm)
    let BU : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧ := ↑(scBlkUnit hu0.unit⁻¹ U')
    let BV : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧ := ↑(scBlkUnit (1 : (F⟦X⟧)ˣ) V')
    let Lm : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧ := ↑L
    let Rm : Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧ := ↑R
    have key : Pσ * H * Pτ = (PowerSeries.X : F⟦X⟧) ^ e • G1 := by
      simp only [Pσ, Pτ, scPerm, Units.val_mk]
      rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm, hHG]
      rfl
    have hval : ((scBlkUnit hu0.unit⁻¹ U' * L * scPerm σ : (Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧)ˣ) :
        Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧) * H *
        ((scPerm τ.symm * R * scBlkUnit 1 V' : (Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧)ˣ) :
          Matrix (Fin (s+1)) (Fin (s+1)) F⟦X⟧) = BU * (Lm * (Pσ * H * Pτ) * Rm) * BV := by
      simp only [BU, Lm, Pσ, Pτ, Rm, BV, Units.val_mul, Matrix.mul_assoc]
    refine Eq.trans hval ?_
    calc BU * (Lm * (Pσ * H * Pτ) * Rm) * BV
        = (PowerSeries.X : F⟦X⟧) ^ e • (BU * (Lm * G1 * Rm) * BV) := by
          rw [key]; simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (PowerSeries.X : F⟦X⟧) ^ e • scBlk 1 ((U' : Matrix _ _ _) * (Matrix.of fun i j =>
            G1 i.succ j.succ - G1 i.succ 0 * ↑hu0.unit⁻¹ * G1 0 j.succ) * (V' : Matrix _ _ _)) := by
          simp only [Lm, Rm]
          rw [hLR]; simp only [BU, BV, scBlkUnit, Units.val_mk, scBlk_mul, Units.val_one]
          congr 2; simp
      _ = _ := by
          have hUV' : (U' : Matrix (Fin s) (Fin s) F⟦X⟧) * (Matrix.of fun i j =>
              G1 i.succ j.succ - G1 i.succ 0 * ↑hu0.unit⁻¹ * G1 0 j.succ) * (V' : Matrix _ _ _) =
              Matrix.of (fun i j => if h : i = j ∧ i.val < d' then
                (PowerSeries.X : F⟦X⟧) ^ (μ ⟨i.val, h.2⟩) else 0) := hUV
          rw [hUV']
          ext1 i j
          refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
          · simp
          · simp [sc_zero_eq_succ]
          · simp [Fin.succ_ne_zero]
          · simp only [Matrix.smul_apply, scBlk_succ_succ, smul_eq_mul, Fin.succ_inj,
              Fin.val_succ, Matrix.of_apply]
            by_cases hij : i = j ∧ i.val < d'
            · rw [dif_pos hij, dif_pos ⟨by rw [hij.1], by omega⟩, ← pow_add]
              rfl
            · rw [dif_neg hij, dif_neg (fun h => hij ⟨h.1, by omega⟩), mul_zero]
end SNF
section RK
lemma sc_extract {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] (v : ι → V) :
    ∃ I : Fin (Module.finrank K (Submodule.span K (Set.range v))) → ι, LinearIndependent K (v ∘ I) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K v
  have : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hc : Module.finrank K (Submodule.span K (Set.range v)) = Fintype.card κ := by
    rw [← hsp, finrank_span_eq_card hli]
  let e : Fin (Module.finrank K (Submodule.span K (Set.range v))) ≃ κ :=
    (finCongr hc).trans (Fintype.equivFin κ).symm
  refine ⟨a ∘ e, ?_⟩
  exact hli.comp e e.injective
lemma sc_minor_of_rank {K : Type*} [Field K] {s : ℕ} (M : Matrix (Fin s) (Fin s) K) :
    ∃ I J : Fin M.rank → Fin s, (M.submatrix I J).det ≠ 0 := by
  obtain ⟨J, hJ⟩ := sc_extract (K := K) M.col
  have hr : M.rank = Module.finrank K (Submodule.span K (Set.range M.col)) :=
    rank_eq_finrank_span_cols M
  let J' : Fin M.rank → Fin s := J ∘ finCongr hr
  have hJ' : LinearIndependent K (M.col ∘ J') := hJ.comp _ (finCongr hr).injective
  let N := M.submatrix id J'
  have hNr : N.rank = M.rank := by
    have h1 : Nᵀ.rank = M.rank := by
      have := LinearIndependent.rank_matrix (M := Nᵀ) (by
        have : Nᵀ.row = M.col ∘ J' := by ext i j; rfl
        rw [this]; exact hJ')
      simpa using this
    rwa [rank_transpose] at h1
  obtain ⟨I, hI⟩ := sc_extract (K := K) N.row
  have hr2 : M.rank = Module.finrank K (Submodule.span K (Set.range N.row)) := by
    exact hNr.symm.trans (rank_eq_finrank_span_row N)
  let I' : Fin M.rank → Fin s := I ∘ finCongr hr2
  have hI' : LinearIndependent K (N.row ∘ I') := hI.comp _ (finCongr hr2).injective
  refine ⟨I', J', ?_⟩
  have hu : IsUnit (M.submatrix I' J') := by
    rw [← linearIndependent_rows_iff_isUnit]
    have : (M.submatrix I' J').row = N.row ∘ I' := by ext i j; rfl
    rw [this]; exact hI'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
lemma sc_rank_of_minor {K : Type*} [Field K] {s δ : ℕ} (M : Matrix (Fin s) (Fin s) K)
    (I J : Fin δ → Fin s) (h : (M.submatrix I J).det ≠ 0) : δ ≤ M.rank := by
  have := rank_submatrix_le M I J
  rw [rank_of_det_ne_zero h, Fintype.card_fin] at this
  exact this
lemma sc_rank_fromBlocks_one {K : Type*} [Field K] (a b : ℕ) :
    (fromBlocks (1 : Matrix (Fin a) (Fin a) K) 0 0 (0 : Matrix (Fin b) (Fin b) K)).rank = a := by
  classical
  rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, rank_diagonal]
  have : Fintype.card {i : Fin a ⊕ Fin b // Sum.elim (fun _ => (1 : K)) (fun _ => 0) i ≠ 0} =
      Fintype.card (Fin a) := by
    refine Fintype.card_congr ⟨fun x => ?_, fun i => ⟨Sum.inl i, by simp⟩, ?_, ?_⟩
    · rcases x with ⟨x, hx⟩
      cases x with
      | inl i => exact i
      | inr i => exact absurd rfl hx
    · rintro ⟨x, hx⟩
      cases x with
      | inl i => rfl
      | inr i => exact absurd rfl hx
    · intro i; rfl
  rw [this, Fintype.card_fin]
lemma sc_rank_map {K L : Type*} [Field K] [Field L] (f : K →+* L) {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m m K) : (A.map f).rank = A.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form A
  have hV' : IsUnit (V.map f) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hV ⊢
    rw [show (V.map f).det = f V.det from (f.map_det V).symm]; exact hV.map f
  have hU' : IsUnit (U.map f) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hU ⊢
    rw [show (U.map f).det = f U.det from (f.map_det U).symm]; exact hU.map f
  have h' : V.map f * A.map f * U.map f =
      (fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) L) 0 0
        (0 : Matrix (Fin (Fintype.card m - A.rank)) (Fin (Fintype.card m - A.rank)) L)).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h]
    ext i j
    simp only [map_apply, submatrix_apply]
    rcases e i with a | a <;> rcases e j with b | b <;> simp [one_apply, apply_ite f]
  have := congrArg Matrix.rank h'
  rw [rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hU'),
    rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hV'),
    rank_submatrix, sc_rank_fromBlocks_one] at this
  exact this
end RK
section SCH
variable {F : Type*} [Field F]
def scCm {a b : Type*} (d : ℕ) (N : Matrix a b F⟦X⟧) : Matrix a b F := fun i j => coeff d (N i j)
lemma scCm_ext {a b : Type*} {N N' : Matrix a b F⟦X⟧} (h : ∀ d, scCm d N = scCm d N') : N = N' :=
  Matrix.ext fun i j => PowerSeries.ext fun d => congrFun (congrFun (h d) i) j
lemma scCm_add {a b : Type*} (d : ℕ) (N N' : Matrix a b F⟦X⟧) :
    scCm d (N + N') = scCm d N + scCm d N' := by
  ext i j; simp [scCm]
lemma scCm_sub {a b : Type*} (d : ℕ) (N N' : Matrix a b F⟦X⟧) :
    scCm d (N - N') = scCm d N - scCm d N' := by
  ext i j; simp [scCm]
lemma scCm_Cmul {a b c : Type*} [Fintype b] (d : ℕ) (M : Matrix a b F) (N : Matrix b c F⟦X⟧) :
    scCm d (M.map C * N) = M * scCm d N := by
  ext i j; simp [scCm, Matrix.mul_apply, map_sum, coeff_C_mul]
lemma scCm_mulC {a b c : Type*} [Fintype b] (d : ℕ) (N : Matrix a b F⟦X⟧) (M : Matrix b c F) :
    scCm d (N * M.map C) = scCm d N * M := by
  ext i j; simp [scCm, Matrix.mul_apply, map_sum, coeff_mul_C]
lemma scCm_Xsmul {a b : Type*} (d : ℕ) (N : Matrix a b F⟦X⟧) :
    scCm d ((X : F⟦X⟧) • N) = if d = 0 then 0 else scCm (d - 1) N := by
  ext i j
  rcases d with _ | d
  · simp [scCm]
  · simp [scCm, coeff_succ_X_mul]
lemma scCm_one {a : Type*} [DecidableEq a] (d : ℕ) :
    scCm d (1 : Matrix a a F⟦X⟧) = if d = 0 then 1 else 0 := by
  ext i j
  by_cases h : i = j
  · subst h; rcases d with _ | d <;> simp [scCm]
  · rcases d with _ | d <;> simp [scCm, one_apply, h]
lemma scCm_mapC {a b : Type*} (d : ℕ) (M : Matrix a b F) :
    scCm d (M.map C) = if d = 0 then M else 0 := by
  ext i j; rcases d with _ | d <;> simp [scCm, coeff_C]
def scNinv {r : ℕ} (Xb : Matrix (Fin r) (Fin r) F) : Matrix (Fin r) (Fin r) F⟦X⟧ :=
  fun i j => mk fun l => ((-1 : F) ^ l • Xb ^ l) i j
lemma scCm_Ninv {r : ℕ} (Xb : Matrix (Fin r) (Fin r) F) (d : ℕ) :
    scCm d (scNinv Xb) = (-1 : F) ^ d • Xb ^ d := by
  ext i j; simp [scCm, scNinv, coeff_mk]
def scD0 {r : ℕ} (Xb : Matrix (Fin r) (Fin r) F) : Matrix (Fin r) (Fin r) F⟦X⟧ :=
  1 + (X : F⟦X⟧) • Xb.map C
lemma scD0_mul_Ninv {r : ℕ} (Xb : Matrix (Fin r) (Fin r) F) : scD0 Xb * scNinv Xb = 1 := by
  apply scCm_ext; intro d
  rw [scD0, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, scCm_add, scCm_Xsmul, scCm_one,
    scCm_Ninv]
  rcases d with _ | d
  · simp
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, scCm_Cmul, scCm_Ninv]
    rw [Matrix.mul_smul, ← pow_succ', pow_succ]; simp
def scH {n r : ℕ} (hr : r ≤ n) (C' : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (n-r)) (Fin (n-r)) F⟦X⟧ :=
  fun i j => mk fun d => schurCoefficient hr C' d i j
lemma scH_eq {n r : ℕ} (hr : r ≤ n) (C' : Matrix (Fin n) (Fin n) F) :
    scH hr C' = (C'.submatrix (bottomIndex hr) (bottomIndex hr)).map C -
      (X : F⟦X⟧) • ((C'.submatrix (bottomIndex hr) (topIndex hr)).map C *
        scNinv (C'.submatrix (topIndex hr) (topIndex hr)) *
        (C'.submatrix (topIndex hr) (bottomIndex hr)).map C) := by
  apply scCm_ext; intro d
  rw [scCm_sub, scCm_Xsmul, scCm_mapC]
  rcases d with _ | d
  · ext i j; simp [scCm, scH, coeff_mk, schurCoefficient]
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, scCm_mulC, scCm_Cmul, scCm_Ninv]
    ext i j
    simp [scCm, scH, coeff_mk, schurCoefficient, pow_succ, Matrix.mul_smul, Matrix.smul_mul]
def scEr (n r : ℕ) : Matrix (Fin n) (Fin n) F := fun i j => if i = j ∧ i.val < r then 1 else 0
def scPser {n : ℕ} (r : ℕ) (C' : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F⟦X⟧ :=
  fun i j => C (scEr n r i j) + X * C (C' i j)
def scEqv {n r : ℕ} (hr : r ≤ n) : Fin r ⊕ Fin (n - r) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))
@[simp] lemma scEqv_inl {n r : ℕ} (hr : r ≤ n) (i : Fin r) : scEqv hr (Sum.inl i) = topIndex hr i := by
  ext; simp [scEqv, topIndex]
@[simp] lemma scEqv_inr {n r : ℕ} (hr : r ≤ n) (i : Fin (n-r)) :
    scEqv hr (Sum.inr i) = bottomIndex hr i := by
  ext; simp [scEqv, bottomIndex]
lemma scPser_blocks {n r : ℕ} (hr : r ≤ n) (C' : Matrix (Fin n) (Fin n) F) :
    (scPser r C').submatrix (scEqv hr) (scEqv hr) =
      fromBlocks (scD0 (C'.submatrix (topIndex hr) (topIndex hr)))
        ((X : F⟦X⟧) • (C'.submatrix (topIndex hr) (bottomIndex hr)).map C)
        ((X : F⟦X⟧) • (C'.submatrix (bottomIndex hr) (topIndex hr)).map C)
        ((X : F⟦X⟧) • (C'.submatrix (bottomIndex hr) (bottomIndex hr)).map C) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · simp only [submatrix_apply, scEqv_inl, fromBlocks_apply₁₁, scD0, scPser, scEr, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [topIndex]
    · have : ¬ (topIndex hr i = topIndex hr j ∧ (topIndex hr i).val < r) := by
        intro h'; apply h; have := congrArg Fin.val h'.1; simp [topIndex] at this; exact Fin.ext this
      simp [this, h]
  · have : ¬ (topIndex hr i = bottomIndex hr j ∧ (topIndex hr i).val < r) := by
      intro h'; have := congrArg Fin.val h'.1; simp [topIndex, bottomIndex] at this; omega
    simp [scPser, scEr, this]
  · have : ¬ (bottomIndex hr i = topIndex hr j ∧ (bottomIndex hr i).val < r) := by
      intro h'; have := h'.2; simp [bottomIndex] at this
    simp [scPser, scEr, this]
  · have : ¬ (bottomIndex hr i = bottomIndex hr j ∧ (bottomIndex hr i).val < r) := by
      intro h'; have := h'.2; simp [bottomIndex] at this
    simp [scPser, scEr, this]
lemma scSchur {n r : ℕ} (hr : r ≤ n) (C' : Matrix (Fin n) (Fin n) F) :
    (X : F⟦X⟧) • (C'.submatrix (bottomIndex hr) (bottomIndex hr)).map C -
      ((X : F⟦X⟧) • (C'.submatrix (bottomIndex hr) (topIndex hr)).map C) *
        scNinv (C'.submatrix (topIndex hr) (topIndex hr)) *
        ((X : F⟦X⟧) • (C'.submatrix (topIndex hr) (bottomIndex hr)).map C) =
      (X : F⟦X⟧) • scH hr C' := by
  rw [scH_eq, smul_sub]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
end SCH
section RK
lemma sc_rank_units_mul {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P M Q : Matrix ι ι K) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    (P * M * Q).rank = M.rank := by
  rw [rank_mul_eq_left_of_isUnit_det _ _ hQ, rank_mul_eq_right_of_isUnit_det _ _ hP]
lemma sc_isUnit_det_map {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : R →+* S) (U : (Matrix ι ι R)ˣ) : IsUnit ((U : Matrix ι ι R).map f).det := by
  rw [show ((U : Matrix ι ι R).map f).det = f (U : Matrix ι ι R).det from (f.map_det _).symm]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit).map f
lemma sc_rank_smul {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : K) (hc : c ≠ 0) (M : Matrix ι ι K) : (c • M).rank = M.rank := by
  have : c • M = (c • (1 : Matrix ι ι K)) * M := by rw [Matrix.smul_mul, Matrix.one_mul]
  rw [this, rank_mul_eq_right_of_isUnit_det]
  rw [det_smul, det_one, mul_one]
  exact (IsUnit.mk0 c hc).pow _
lemma sc_card_lt (s d : ℕ) (hd : d ≤ s) : Fintype.card {i : Fin s // i.val < d} = d := by
  rw [Fintype.card_congr (show {i : Fin s // i.val < d} ≃ Fin d from
    ⟨fun x => ⟨x.1.val, x.2⟩, fun a => ⟨⟨a.val, lt_of_lt_of_le a.2 hd⟩, a.2⟩,
      fun x => rfl, fun a => rfl⟩), Fintype.card_fin]
lemma sc_rank_fromBlocks_one_left {K : Type*} [Field K] (a b : ℕ) (M : Matrix (Fin b) (Fin b) K) :
    (fromBlocks (1 : Matrix (Fin a) (Fin a) K) 0 0 M).rank = a + M.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form M
  obtain ⟨V, rfl⟩ := hV
  obtain ⟨U, rfl⟩ := hU
  have hM : M = (↑(V⁻¹) : Matrix (Fin b) (Fin b) K) * ((fromBlocks 1 0 0 0).submatrix e e) *
      (↑(U⁻¹) : Matrix (Fin b) (Fin b) K) := by
    rw [← h]; simp [Matrix.mul_assoc]
  have hdet : ∀ W : (Matrix (Fin b) (Fin b) K)ˣ,
      IsUnit (fromBlocks (1 : Matrix (Fin a) (Fin a) K) 0 0 (W : Matrix (Fin b) (Fin b) K)).det := by
    intro W
    rw [det_fromBlocks_zero₂₁, det_one, one_mul]
    exact (Matrix.isUnit_iff_isUnit_det _).mp W.isUnit
  have hfac : fromBlocks (1 : Matrix (Fin a) (Fin a) K) 0 0 M =
      fromBlocks 1 0 0 (↑(V⁻¹) : Matrix (Fin b) (Fin b) K) *
        fromBlocks 1 0 0 ((fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0
          (0 : Matrix (Fin (Fintype.card (Fin b) - M.rank)) (Fin (Fintype.card (Fin b) - M.rank)) K)).submatrix e e) *
        fromBlocks 1 0 0 (↑(U⁻¹) : Matrix (Fin b) (Fin b) K) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rw [← hM]
  rw [hfac, sc_rank_units_mul _ _ _ (hdet _) (hdet _)]
  have hsub : fromBlocks (1 : Matrix (Fin a) (Fin a) K) 0 0
      ((fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0
          (0 : Matrix (Fin (Fintype.card (Fin b) - M.rank)) (Fin (Fintype.card (Fin b) - M.rank)) K)).submatrix e e) =
      (diagonal (Sum.elim (fun _ : Fin a => (1 : K))
        (Sum.elim (fun _ : Fin M.rank => (1 : K)) (fun _ : Fin (Fintype.card (Fin b) - M.rank) => 0)))).submatrix
        (Equiv.sumCongr (Equiv.refl _) e) (Equiv.sumCongr (Equiv.refl _) e) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp [diagonal_apply, one_apply]
    · simp [diagonal_apply]
    · simp [diagonal_apply]
    · simp only [fromBlocks_apply₂₂, submatrix_apply, Equiv.sumCongr_apply, Sum.map_inr]
      rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal]
      simp only [diagonal_apply, Sum.elim_inr]
      by_cases hij : i = j
      · subst hij; simp
      · have : e i ≠ e j := fun h' => hij (e.injective h')
        simp [hij, this]
  rw [hsub, rank_submatrix, rank_diagonal]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp
def scι (F : Type*) [Field F] : F⟦X⟧ →+* FractionRing F⟦X⟧ := algebraMap _ _
lemma scι_inj (F : Type*) [Field F] : Function.Injective (scι F) :=
  IsFractionRing.injective F⟦X⟧ (FractionRing F⟦X⟧)
variable {F : Type*} [Field F]
lemma sc_rank_snf_map (s d : ℕ) (hd : d ≤ s) (ν : Fin d → ℕ) :
    ((snfDiag (F := F) s d ν).map (scι F)).rank = d := by
  classical
  have hx : ∀ k, scι F ((X : F⟦X⟧) ^ k) ≠ 0 := fun k h =>
    pow_ne_zero k PowerSeries.X_ne_zero ((scι_inj F) (h.trans (map_zero _).symm))
  have : (snfDiag (F := F) s d ν).map (scι F) =
      diagonal (fun i : Fin s => if h : i.val < d then scι F ((X : F⟦X⟧) ^ ν ⟨i.val, h⟩) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : i.val < d <;> simp [snfDiag, h]
    · simp [snfDiag, hij, diagonal_apply_ne _ hij]
  rw [this, rank_diagonal]
  have hne : ∀ i : Fin s, ((if h : i.val < d then scι F ((X : F⟦X⟧) ^ ν ⟨i.val, h⟩) else 0) ≠ 0)
      ↔ i.val < d := by
    intro i; by_cases h : i.val < d
    · simp only [h, dite_true, ne_eq, iff_true]; exact hx _
    · simp [h]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hne), sc_card_lt s d hd]
lemma sc_smith_eq {s d : ℕ} {H : Matrix (Fin s) (Fin s) F⟦X⟧} {ν : Fin d → ℕ}
    {U V : (Matrix (Fin s) (Fin s) F⟦X⟧)ˣ} (hS : IsSmithDecomposition H ν U V) :
    H = (↑(U⁻¹) : Matrix (Fin s) (Fin s) F⟦X⟧) * snfDiag s d ν * (↑(V⁻¹) : Matrix (Fin s) (Fin s) F⟦X⟧) := by
  have h1 : (U : Matrix (Fin s) (Fin s) F⟦X⟧) * H * (V : Matrix (Fin s) (Fin s) F⟦X⟧) =
    snfDiag s d ν := hS.2.2
  rw [← h1]; simp [Matrix.mul_assoc]
lemma sc_rank_H_smith {s d : ℕ} {H : Matrix (Fin s) (Fin s) F⟦X⟧} {ν : Fin d → ℕ}
    {U V : (Matrix (Fin s) (Fin s) F⟦X⟧)ˣ} (hS : IsSmithDecomposition H ν U V) :
    (H.map (scι F)).rank = d := by
  rw [sc_smith_eq hS, Matrix.map_mul, Matrix.map_mul,
    sc_rank_units_mul _ _ _ (sc_isUnit_det_map _ _) (sc_isUnit_det_map _ _),
    sc_rank_snf_map _ _ hS.1]
lemma sc_rank_Pser {n r : ℕ} (hr : r ≤ n) (C' : Matrix (Fin n) (Fin n) F) :
    ((scPser r C').map (scι F)).rank = r + ((scH hr C').map (scι F)).rank := by
  classical
  rw [← rank_submatrix ((scPser r C').map (scι F)) (scEqv hr) (scEqv hr), submatrix_map,
    scPser_blocks]
  let _ : Invertible (scD0 (C'.submatrix (topIndex hr) (topIndex hr))) :=
    ⟨scNinv _, mul_eq_one_comm.mp (scD0_mul_Ninv _), scD0_mul_Ninv _⟩
  rw [fromBlocks_eq_of_invertible₁₁]
  rw [show ⅟(scD0 (C'.submatrix (topIndex hr) (topIndex hr))) =
    scNinv (C'.submatrix (topIndex hr) (topIndex hr)) from rfl, scSchur]
  rw [Matrix.map_mul, Matrix.map_mul, sc_rank_units_mul]
  rotate_left
  · rw [show ((fromBlocks (1 : Matrix (Fin r) (Fin r) F⟦X⟧) 0 _ 1).map (scι F)).det = scι F (fromBlocks
      (1 : Matrix (Fin r) (Fin r) F⟦X⟧) 0 _ 1).det from ((scι F).map_det _).symm,
      det_fromBlocks_zero₁₂]; simp
  · rw [show ((fromBlocks (1 : Matrix (Fin r) (Fin r) F⟦X⟧) _ 0 1).map (scι F)).det = scι F (fromBlocks
      (1 : Matrix (Fin r) (Fin r) F⟦X⟧) _ 0 1).det from ((scι F).map_det _).symm,
      det_fromBlocks_zero₂₁]; simp
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]
  have hfac : ∀ (A : Matrix (Fin r) (Fin r) (FractionRing F⟦X⟧))
      (Y : Matrix (Fin (n - r)) (Fin (n - r)) (FractionRing F⟦X⟧)),
      fromBlocks A 0 0 Y = fromBlocks A 0 0 1 * fromBlocks 1 0 0 Y := by
    intro A Y
    rw [fromBlocks_multiply]; simp
  rw [hfac, rank_mul_eq_right_of_isUnit_det]
  · rw [sc_rank_fromBlocks_one_left]
    congr 1
    have : ((X : F⟦X⟧) • scH hr C').map (scι F) = scι F X • (scH hr C').map (scι F) := by
      ext i j; simp
    rw [this, sc_rank_smul]
    intro h
    exact PowerSeries.X_ne_zero ((scι_inj F) (h.trans (map_zero _).symm))
  · rw [det_fromBlocks_zero₂₁, det_one, mul_one,
      show ((scD0 (C'.submatrix (topIndex hr) (topIndex hr))).map (scι F)).det =
        scι F (scD0 (C'.submatrix (topIndex hr) (topIndex hr))).det from ((scι F).map_det _).symm]
    exact (Matrix.isUnit_det_of_right_inverse (scD0_mul_Ninv _)).map _
end RK
section SUM
variable {F : Type*} [Field F]
lemma sc_minor_of_rank_eq {K : Type*} [Field K] {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (δ : ℕ)
    (h : M.rank = δ) : ∃ I J : Fin δ → Fin s, (M.submatrix I J).det ≠ 0 := by
  subst h; exact sc_minor_of_rank M
lemma sc_submatrix_mul3 {R : Type*} [CommRing R] {a b c e f g : Type*} [Fintype b] [Fintype c]
    (P : Matrix a b R) (Q : Matrix b c R) (S : Matrix c e R) (I : f → a) (J : g → e) :
    (P * Q * S).submatrix I J = P.submatrix I id * Q * S.submatrix id J := by
  ext i j; simp [Matrix.mul_apply]
lemma sc_schur_sub {R : Type*} [CommRing R] {a r d : ℕ} (Z : Matrix (Fin a) (Fin a) R)
    (P : Matrix (Fin a) (Fin r) R) (N : Matrix (Fin r) (Fin r) R) (Q : Matrix (Fin r) (Fin a) R)
    (I J : Fin d → Fin a) :
    Z.submatrix I J - P.submatrix I id * N * Q.submatrix id J = (Z - P * N * Q).submatrix I J := by
  ext i j; simp [Matrix.mul_apply]
lemma sc_snf_minor {s d : ℕ} (hd : d ≤ s) (ν : Fin d → ℕ) (P R : Matrix (Fin s) (Fin s) F⟦X⟧)
    (I J : Fin d → Fin s) :
    (X : F⟦X⟧) ^ (∑ i, ν i) ∣ ((P * snfDiag s d ν * R).submatrix I J).det := by
  classical
  have hrow : ∀ x l, (P * snfDiag (F := F) s d ν : Matrix (Fin s) (Fin s) F⟦X⟧) x l =
      if h : l.val < d then P x l * X ^ ν ⟨l.val, h⟩ else 0 := by
    intro x l
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · by_cases h : l.val < d <;> simp [snfDiag, h]
    · intro k _ hk; simp [snfDiag, hk]
    · simp
  have hent : ∀ x y, (P * snfDiag (F := F) s d ν * R : Matrix (Fin s) (Fin s) F⟦X⟧) x y =
      ∑ a : Fin d, P x (Fin.castLE hd a) * X ^ ν a * R (Fin.castLE hd a) y := by
    intro x y
    rw [Matrix.mul_apply]; simp_rw [hrow]
    symm
    apply Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd)
    · intro l hl
      have : ¬ l.val < d := fun h => hl ⟨⟨l.val, h⟩, Fin.ext rfl⟩
      simp [this]
    · intro a; simp [a.2]
  have hfac : (P * snfDiag s d ν * R).submatrix I J =
      (Matrix.of fun i a => P (I i) (Fin.castLE hd a)) * diagonal (fun a => (X : F⟦X⟧) ^ ν a) *
        (Matrix.of fun a j => R (Fin.castLE hd a) (J j)) := by
    ext i j
    rw [submatrix_apply, hent, Matrix.mul_apply]
    simp [mul_diagonal]
  rw [hfac, det_mul, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
theorem sc_sum_le {n r : ℕ} (hr : r ≤ n) (C' : Matrix (Fin n) (Fin n) F) {d : ℕ} (ν : Fin d → ℕ)
    (U V : (Matrix (Fin (n - r)) (Fin (n - r)) F⟦X⟧)ˣ)
    (hS : IsSmithDecomposition (scH hr C') ν U V) : ∑ i, ν i ≤ r := by
  classical
  have hrk : ((scH hr C').map (scι F)).rank = d := sc_rank_H_smith hS
  obtain ⟨I, J, hIJ⟩ := sc_minor_of_rank_eq ((scH hr C').map (scι F)) d hrk
  have hHIJ : ((scH hr C').submatrix I J).det ≠ 0 := by
    intro h; apply hIJ
    rw [submatrix_map, show (((scH hr C').submatrix I J).map (scι F)).det =
      scι F ((scH hr C').submatrix I J).det from ((scι F).map_det _).symm, h, map_zero]
  have hdvdH : (X : F⟦X⟧) ^ (∑ i, ν i) ∣ ((scH hr C').submatrix I J).det := by
    rw [sc_smith_eq hS]; exact sc_snf_minor hS.1 ν _ _ I J
  let ρI : Fin r ⊕ Fin d → Fin n := Sum.elim (topIndex hr) (fun i => bottomIndex hr (I i))
  let ρJ : Fin r ⊕ Fin d → Fin n := Sum.elim (topIndex hr) (fun j => bottomIndex hr (J j))
  have hblk : (scPser r C').submatrix ρI ρJ =
      ((scPser r C').submatrix (scEqv hr) (scEqv hr)).submatrix (Sum.map id I) (Sum.map id J) := by
    ext x y; rcases x with i | i <;> rcases y with j | j <;> simp [ρI, ρJ]
  rw [scPser_blocks] at hblk
  have hfb : ∀ (A : Matrix (Fin r) (Fin r) F⟦X⟧) (B : Matrix (Fin r) (Fin (n-r)) F⟦X⟧)
      (Cm : Matrix (Fin (n-r)) (Fin r) F⟦X⟧) (D : Matrix (Fin (n-r)) (Fin (n-r)) F⟦X⟧),
      (fromBlocks A B Cm D).submatrix (Sum.map id I) (Sum.map id J) =
        fromBlocks A (B.submatrix id J) (Cm.submatrix I id) (D.submatrix I J) := by
    intro A B Cm D; ext x y; rcases x with i | i <;> rcases y with j | j <;> rfl
  rw [hfb] at hblk
  let _ : Invertible (scD0 (C'.submatrix (topIndex hr) (topIndex hr))) :=
    ⟨scNinv _, mul_eq_one_comm.mp (scD0_mul_Ninv _), scD0_mul_Ninv _⟩
  have hdetM : ((scPser r C').submatrix ρI ρJ).det =
      (scD0 (C'.submatrix (topIndex hr) (topIndex hr))).det *
        ((X : F⟦X⟧) ^ d * ((scH hr C').submatrix I J).det) := by
    rw [hblk, det_fromBlocks₁₁]
    congr 1
    rw [show ⅟(scD0 (C'.submatrix (topIndex hr) (topIndex hr))) =
      scNinv (C'.submatrix (topIndex hr) (topIndex hr)) from rfl, sc_schur_sub, scSchur,
      show ((X : F⟦X⟧) • scH hr C').submatrix I J = (X : F⟦X⟧) • (scH hr C').submatrix I J from rfl,
      det_smul, Fintype.card_fin]
  have hpoly : (scPser r C').submatrix ρI ρJ =
      ((Polynomial.X : Polynomial F) • (C'.submatrix ρI ρJ).map Polynomial.C +
        ((scEr n r).submatrix ρI ρJ).map Polynomial.C).map Polynomial.coeToPowerSeries.ringHom := by
    refine Matrix.ext fun x y => ?_
    simp only [scPser, submatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
    ring
  have hq : ((scPser r C').submatrix ρI ρJ).det =
      Polynomial.coeToPowerSeries.ringHom (((Polynomial.X : Polynomial F) •
        (C'.submatrix ρI ρJ).map Polynomial.C + ((scEr n r).submatrix ρI ρJ).map Polynomial.C).det) := by
    rw [hpoly, RingHom.map_det]; rfl
  have hdeg := Polynomial.natDegree_det_X_add_C_le (C'.submatrix ρI ρJ) ((scEr n r).submatrix ρI ρJ)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hdeg
  set q := ((Polynomial.X : Polynomial F) • (C'.submatrix ρI ρJ).map Polynomial.C +
        ((scEr n r).submatrix ρI ρJ).map Polynomial.C).det with hqdef
  have hD0 : (scD0 (C'.submatrix (topIndex hr) (topIndex hr))).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (scD0_mul_Ninv _)).ne_zero
  have hqne : q ≠ 0 := by
    intro h0
    have : ((scPser r C').submatrix ρI ρJ).det = 0 := by rw [hq, h0, map_zero]
    rw [hdetM] at this
    exact mul_ne_zero hD0 (mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hHIJ) this
  have hdvd : (X : F⟦X⟧) ^ (d + ∑ i, ν i) ∣ Polynomial.coeToPowerSeries.ringHom q := by
    rw [← hq, hdetM, pow_add]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hdvdH) _
  rw [PowerSeries.X_pow_dvd_iff] at hdvd
  have hlead : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
  by_contra hcon
  have := hdvd q.natDegree (by omega)
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at this
  exact hlead this
end SUM
section GLUE
lemma sc_schurCoefficient_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n r : ℕ}
    (hr : r ≤ n) (C : Matrix (Fin n) (Fin n) R) (d : ℕ) :
    (schurCoefficient hr C d).map f = schurCoefficient hr (C.map f) d := by
  simp only [schurCoefficient]
  rcases d with _ | d
  · rfl
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    have hpow : ∀ k (M : Matrix (Fin r) (Fin r) R), (M ^ k).map f = (M.map f) ^ k :=
      fun k M => map_pow f.mapMatrix M k
    have hsm : ∀ (c : R) (M : Matrix (Fin (n-r)) (Fin (n-r)) R), (c • M).map f = f c • M.map f := by
      intro c M; ext i j; simp
    rw [hsm, Matrix.map_mul, Matrix.map_mul, hpow, map_pow, map_neg, map_one]
    rfl
lemma sc_truncatedSchur_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n r : ℕ}
    (hr : r ≤ n) (C : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (truncatedSchur hr C k).map f = truncatedSchur hr (C.map f) k := by
  ext u v
  simp only [truncatedSchur, Matrix.map_apply]
  split_ifs
  · rw [← sc_schurCoefficient_map]; rfl
  · simp
lemma sc_truncatedSchur_eq {F : Type*} [Field F] {n r : ℕ} (hr : r ≤ n)
    (C : Matrix (Fin n) (Fin n) F) (k : ℕ) : truncatedSchur hr C k = scJ k (scH hr C) := by
  ext u v; simp [truncatedSchur, scJ, scH, coeff_mk]
lemma sc_schurSeries_eq {n m : ℕ} {A : QMatrix n} (S : Normalization A) (B : Fin m → QMatrix n) :
    schurSeries S B = scH S.le ((polynomialPencil (normalizedTuple S B)).map
      (algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m))) := by
  refine Matrix.ext fun i j => PowerSeries.ext fun d => ?_
  simp only [schurSeries, scH, coeff_mk]
  rw [← sc_schurCoefficient_map]; rfl
lemma sc_pp_eq {n m : ℕ} (B : Fin m → QMatrix n) :
    polynomialPencil B = ∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) ℚ) • (B i).map MvPolynomial.C := by
  ext u v; simp [polynomialPencil, Matrix.sum_apply]
lemma sc_pencil_normalized {n m : ℕ} {A : QMatrix n} (S : Normalization A) (B : Fin m → QMatrix n) :
    (polynomialPencil (normalizedTuple S B)).map
        (algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m)) =
      (S.left : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) * genericPencil B *
        (S.right : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) := by
  have hC : ∀ (M : QMatrix n), (M.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin m) ℚ)).map
      (algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m)) =
      M.map (algebraMap ℚ (RationalFunctions m)) := by
    intro M
    have : (algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m)).comp MvPolynomial.C =
      algebraMap ℚ (RationalFunctions m) := RingHom.ext_rat _ _
    ext i j
    simp only [Matrix.map_apply]
    exact congrFun (congrArg DFunLike.coe this) (M i j)
  have hG : genericPencil B = (polynomialPencil B).map
      (algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m)) := rfl
  have hN : polynomialPencil (normalizedTuple S B) =
      (S.left : QMatrix n).map MvPolynomial.C * polynomialPencil B *
        (S.right : QMatrix n).map MvPolynomial.C := by
    rw [sc_pp_eq, sc_pp_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [normalizedTuple]
    rw [Matrix.map_mul, Matrix.map_mul]
  rw [hN, Matrix.map_mul, Matrix.map_mul, hC, hC, hG]
variable {F : Type*} [Field F]
lemma sc_coe_inj : Function.Injective
    ((scι F).comp (Polynomial.coeToPowerSeries.ringHom : Polynomial F →+* F⟦X⟧)) := by
  intro p q h
  simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply] at h
  exact Polynomial.coe_injective F ((scι_inj F) h)
def scLift (F : Type*) [Field F] : FractionRing (Polynomial F) →+* FractionRing F⟦X⟧ :=
  IsFractionRing.lift (sc_coe_inj (F := F))
lemma sc_affine_rank {n r : ℕ} (A' C' Lu Ru : Matrix (Fin n) (Fin n) F)
    (hL : IsUnit Lu.det) (hR : IsUnit Ru.det) (hnorm : Lu * A' * Ru = scEr n r) :
    (affinePencil A' C').rank = ((scPser r (Lu * C' * Ru)).map (scι F)).rank := by
  classical
  rw [← sc_rank_map (scLift F) (affinePencil A' C')]
  have h1 : (affinePencil A' C').map (scLift F) =
      (A'.map PowerSeries.C + (X : F⟦X⟧) • C'.map PowerSeries.C).map (scι F) := by
    refine Matrix.ext fun i j => ?_
    simp only [affinePencil, Matrix.map_apply, scLift, IsFractionRing.lift_algebraMap,
      RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
  have h2 : scPser r (Lu * C' * Ru) = Lu.map PowerSeries.C *
      (A'.map PowerSeries.C + (X : F⟦X⟧) • C'.map PowerSeries.C) * Ru.map PowerSeries.C := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, hnorm]
    refine Matrix.ext fun i j => ?_
    simp [scPser]
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl
  have hdet : ∀ W : Matrix (Fin n) (Fin n) F, IsUnit W.det →
      IsUnit ((W.map PowerSeries.C).map (scι F)).det := by
    intro W hW
    rw [show ((W.map PowerSeries.C).map (scι F)).det = scι F (W.map PowerSeries.C).det from
      ((scι F).map_det _).symm, show (W.map PowerSeries.C).det = PowerSeries.C W.det from
      ((PowerSeries.C : F →+* F⟦X⟧).map_det _).symm]
    exact (hW.map _).map _
  rw [h1, h2, Matrix.map_mul, Matrix.map_mul, sc_rank_units_mul _ _ _ (hdet _ hL) (hdet _ hR)]
lemma sc_normal_map {n : ℕ} {A : QMatrix n} (S : Normalization A) {K : Type*} [Field K]
    (f : ℚ →+* K) :
    (S.left : QMatrix n).map f * A.map f * (S.right : QMatrix n).map f = scEr n S.r := by
  have hn : (S.left : QMatrix n) * A * (S.right : QMatrix n) = scEr n S.r := S.normal
  rw [← Matrix.map_mul, ← Matrix.map_mul, hn]
  ext i j; simp only [Matrix.map_apply, scEr]; split_ifs <;> simp
lemma sc_normalization_exists {n : ℕ} (A : QMatrix n) : Nonempty (Normalization A) := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form A
  obtain ⟨V, rfl⟩ := hV
  obtain ⟨U, rfl⟩ := hU
  have hρ : A.rank ≤ n := rank_le_width A
  let σ' : Fin n ≃ Fin A.rank ⊕ Fin (Fintype.card (Fin n) - A.rank) :=
    (scEqv hρ).symm.trans (Equiv.sumCongr (Equiv.refl _) (finCongr (by simp)))
  let τ : Fin n ≃ Fin n := σ'.trans e.symm
  let P : (QMatrix n)ˣ := ⟨τ.toPEquiv.toMatrix, τ.symm.toPEquiv.toMatrix,
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl],
    by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]⟩
  refine ⟨⟨A.rank, hρ, rfl, P * V, U * P⁻¹, ?_⟩⟩
  have hm : ((P * V : (QMatrix n)ˣ) : QMatrix n) * A * ((U * P⁻¹ : (QMatrix n)ˣ) : QMatrix n) =
      (P : QMatrix n) * ((V : QMatrix n) * A * U) * ((P⁻¹ : (QMatrix n)ˣ) : QMatrix n) := by
    simp only [Units.val_mul, Matrix.mul_assoc]
  rw [hm, h]
  show τ.toPEquiv.toMatrix * _ * τ.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
  funext i j
  simp only [submatrix_apply, id, τ, Equiv.trans_apply, Equiv.apply_symm_apply]
  obtain ⟨a, rfl⟩ := (scEqv hρ).surjective i
  obtain ⟨b, rfl⟩ := (scEqv hρ).surjective j
  simp only [σ', Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply]
  rcases a with a | a <;> rcases b with b | b
  · simp [one_apply, topIndex, Fin.ext_iff]
  · have : ¬ (topIndex hρ a = bottomIndex hρ b) := by
      intro h'; have := congrArg Fin.val h'; simp [topIndex, bottomIndex] at this; omega
    simp [this]
  · simp [bottomIndex]
  · simp [bottomIndex]
end GLUE
section FIN
theorem sc_key {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n) (S : Normalization A)
    (h43 : (affinePencil (A.map (algebraMap ℚ (RationalFunctions m))) (genericPencil B)).rank =
      commutativeRank B) :
    commutativeRank B = S.r + ((scH S.le
      ((S.left : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) * genericPencil B *
        (S.right : QMatrix n).map (algebraMap ℚ (RationalFunctions m)))).map
          (scι (RationalFunctions m))).rank := by
  rw [← h43, sc_affine_rank (A.map (algebraMap ℚ (RationalFunctions m))) (genericPencil B) _ _
    (sc_isUnit_det_map _ S.left) (sc_isUnit_det_map _ S.right) (sc_normal_map S _), sc_rank_Pser]
theorem sc_claim_4_4 {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n) (S : Normalization A)
    (h43 : (affinePencil (A.map (algebraMap ℚ (RationalFunctions m))) (genericPencil B)).rank =
      commutativeRank B) :
    (∃ (ν : Fin (commutativeRank B - S.r) → ℕ)
      (U V : (Matrix (Fin (n-S.r)) (Fin (n-S.r))
        (PowerSeries (RationalFunctions m)))ˣ),
      IsSmithDecomposition (schurSeries S B) ν U V) ∧
    ∀ (ν : Fin (commutativeRank B - S.r) → ℕ)
      (U V : (Matrix (Fin (n-S.r)) (Fin (n-S.r))
        (PowerSeries (RationalFunctions m)))ˣ),
      IsSmithDecomposition (schurSeries S B) ν U V → ∑ i, ν i ≤ S.r := by
  have hser : schurSeries S B = scH S.le
      ((S.left : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) * genericPencil B *
        (S.right : QMatrix n).map (algebraMap ℚ (RationalFunctions m))) := by
    rw [sc_schurSeries_eq, sc_pencil_normalized]
  constructor
  · obtain ⟨d, ν, U, V, hS⟩ := sc_snf_exists (n - S.r) (scH S.le
      ((S.left : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) * genericPencil B *
        (S.right : QMatrix n).map (algebraMap ℚ (RationalFunctions m))))
    have hk := sc_key B A S h43
    rw [sc_rank_H_smith hS] at hk
    have hd : d = commutativeRank B - S.r := by omega
    subst hd
    refine ⟨ν, U, V, ?_⟩
    rw [hser]; exact hS
  · intro ν U V hS
    rw [hser] at hS
    exact sc_sum_le S.le _ ν U V hS
theorem sc_theorem_4_2 {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n)
    (h43 : ∀ S : Normalization A,
      (affinePencil (A.map (algebraMap ℚ (RationalFunctions m))) (genericPencil B)).rank =
        commutativeRank B) :
    Nonempty (Normalization A) ∧ ∀ S : Normalization A, ∀ k : ℕ, 0 < k →
      (k : ℤ) * (commutativeRank B : ℤ) - ((k : ℤ)+1) * (S.r : ℤ) ≤
        ((genericJ S B k).rank : ℤ) := by
  refine ⟨sc_normalization_exists A, fun S k _ => ?_⟩
  obtain ⟨d, ν, U, V, hS⟩ := sc_snf_exists (n - S.r) (scH S.le
      ((S.left : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) * genericPencil B *
        (S.right : QMatrix n).map (algebraMap ℚ (RationalFunctions m))))
  have hk := sc_key B A S (h43 S)
  rw [sc_rank_H_smith hS] at hk
  have hsum := sc_sum_le S.le _ ν U V hS
  have hJ : genericJ S B k = scJ k (scH S.le
      ((S.left : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) * genericPencil B *
        (S.right : QMatrix n).map (algebraMap ℚ (RationalFunctions m)))) := by
    unfold genericJ polynomialJ
    rw [sc_truncatedSchur_map, sc_pencil_normalized, sc_truncatedSchur_eq]
  have hrank : (scJ k (scH S.le
      ((S.left : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) * genericPencil B *
        (S.right : QMatrix n).map (algebraMap ℚ (RationalFunctions m))))).rank =
      (scJ k (snfDiag (F := RationalFunctions m) (n - S.r) d ν)).rank := by
    rw [← scJ_rank_units k _ U V]
    have : (U : Matrix (Fin (n - S.r)) (Fin (n - S.r)) (RationalFunctions m)⟦X⟧) *
        scH S.le ((S.left : QMatrix n).map (algebraMap ℚ (RationalFunctions m)) * genericPencil B *
        (S.right : QMatrix n).map (algebraMap ℚ (RationalFunctions m))) *
        (V : Matrix (Fin (n - S.r)) (Fin (n - S.r)) (RationalFunctions m)⟦X⟧) =
        snfDiag (n - S.r) d ν := hS.2.2
    rw [this]
  have hlow := scJ_snf_lower (F := RationalFunctions m) k d hS.1 ν
  rw [hJ, hrank]
  have hsum' : (∑ i, (ν i : ℤ)) ≤ (S.r : ℤ) := by exact_mod_cast hsum
  rw [hk]
  push_cast
  have : (k : ℤ) * ((S.r : ℤ) + d) - ((k : ℤ) + 1) * S.r = k * d - S.r := by ring
  linarith
theorem sc_lemma_5_2 {n : ℕ} (A C : QMatrix n) (S : Normalization A)
    (k : ℕ) :
    ((scalarJ S C k).rank : ℤ) ≤
      (k : ℤ) * (((affinePencil A C).rank : ℤ) - (S.r : ℤ)) := by
  obtain ⟨d, ν, U, V, hS⟩ := sc_snf_exists (n - S.r)
    (scH S.le ((S.left : QMatrix n) * C * (S.right : QMatrix n)))
  have hn : (S.left : QMatrix n) * A * (S.right : QMatrix n) = scEr n S.r := S.normal
  have hkey : (affinePencil A C).rank = S.r + d := by
    rw [sc_affine_rank A C _ _ ((Matrix.isUnit_iff_isUnit_det _).mp S.left.isUnit)
      ((Matrix.isUnit_iff_isUnit_det _).mp S.right.isUnit) hn, sc_rank_Pser S.le, sc_rank_H_smith hS]
  have hJ : scalarJ S C k = scJ k (scH S.le ((S.left : QMatrix n) * C * (S.right : QMatrix n))) :=
    sc_truncatedSchur_eq _ _ _
  have hup : (scJ k (scH S.le ((S.left : QMatrix n) * C * (S.right : QMatrix n)))).rank ≤ k * d := by
    rw [← scJ_rank_units k _ U V]
    have : (U : Matrix (Fin (n - S.r)) (Fin (n - S.r)) ℚ⟦X⟧) *
        scH S.le ((S.left : QMatrix n) * C * (S.right : QMatrix n)) *
        (V : Matrix (Fin (n - S.r)) (Fin (n - S.r)) ℚ⟦X⟧) = snfDiag (n - S.r) d ν := hS.2.2
    rw [this]; exact scJ_snf_upper k d ν
  rw [hJ, hkey]
  push_cast
  have : ((scJ k (scH S.le ((S.left : QMatrix n) * C * (S.right : QMatrix n)))).rank : ℤ) ≤
      (k : ℤ) * d := by exact_mod_cast hup
  linarith
end FIN
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution {n m : ℕ} (B : Fin m → QMatrix n) (A : QMatrix n)
    (hA : A ∈ matrixSpace B) (S : Normalization A) :
    (∃ (ν : Fin (commutativeRank B - S.r) → ℕ)
      (U V : (Matrix (Fin (n-S.r)) (Fin (n-S.r))
        (PowerSeries (RationalFunctions m)))ˣ),
      IsSmithDecomposition (schurSeries S B) ν U V) ∧
    ∀ (ν : Fin (commutativeRank B - S.r) → ℕ)
      (U V : (Matrix (Fin (n-S.r)) (Fin (n-S.r))
        (PowerSeries (RationalFunctions m)))ˣ),
      IsSmithDecomposition (schurSeries S B) ν U V → ∑ i, ν i ≤ S.r :=
  sc_claim_4_4 B A S (claim_4_3 B A hA)
