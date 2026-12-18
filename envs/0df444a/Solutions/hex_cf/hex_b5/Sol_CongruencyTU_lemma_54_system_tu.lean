-- Prove2me | solution 1 for CongruencyTU.lemma_54_system_tu
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T07:26:04.658618+00:00
-- url     : https://prove2.me/submissions/e8ee9a96-4d64-4ca8-aee7-cca991b769f2

import Mathlib
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_e0.hex_fe.Def_CongruencyTU_Sums
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Part 1 -/

open Matrix

namespace TU3

abbrev Sg : Set ℤ := Set.range (SignType.cast : SignType → ℤ)

theorem mem_Sg {x : ℤ} : x ∈ Sg ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩

theorem Sg_neg {x : ℤ} (h : x ∈ Sg) : -x ∈ Sg := by
  rw [mem_Sg] at *; omega

theorem Sg_mul {x y : ℤ} (hx : x ∈ Sg) (hy : y ∈ Sg) : x * y ∈ Sg := by
  rw [mem_Sg] at *
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp

theorem key_arith {p q x y : ℤ} (hp : p ∈ Sg) (hq : q ∈ Sg) (hx : x ∈ Sg) (hy : y ∈ Sg)
    (hpx : x + p ∈ Sg) (hqy : y + q ∈ Sg) : p * q - x * y ∈ Sg := by
  rw [mem_Sg] at *
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all

theorem det_submatrix_equivs {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (σ τ : ι ≃ κ) (N : Matrix κ κ ℤ) :
    (N.submatrix σ τ).det = N.det ∨ (N.submatrix σ τ).det = -N.det := by
  have hN : N.submatrix σ τ = (N.submatrix σ σ).submatrix id (τ.trans σ.symm) := by
    ext i j; simp
  rw [hN, det_permute', det_submatrix_equiv_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (τ.trans σ.symm)) with h | h <;> simp [h]

theorem Sg_of_det_submatrix_equivs {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (σ τ : ι ≃ κ) (N : Matrix κ κ ℤ) (h : N.det ∈ Sg) :
    (N.submatrix σ τ).det ∈ Sg := by
  rcases det_submatrix_equivs σ τ N with e | e <;> rw [e]
  · exact h
  · exact Sg_neg h

/-- Determinant of a block matrix whose off-diagonal blocks each carry a single `1`. -/
theorem det_two_unit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m m ℤ) (Z : Matrix n n ℤ) (i0 j1 : m) (i1 j0 : n) :
    (fromBlocks X (of fun i j => if i = i0 ∧ j = j0 then (1 : ℤ) else 0)
      (of fun i j => if i = i1 ∧ j = j1 then (1 : ℤ) else 0) Z).det
      = X.det * Z.det - (updateRow X i0 (Pi.single j1 1)).det *
          (updateRow Z i1 (Pi.single j0 1)).det := by
  set E : Matrix m n ℤ := of fun i j => if i = i0 ∧ j = j0 then (1 : ℤ) else 0
  set F : Matrix n m ℤ := of fun i j => if i = i1 ∧ j = j1 then (1 : ℤ) else 0
  set Y := fromBlocks X E F Z
  let r1 : m ⊕ n → ℤ := Sum.elim (X i0) 0
  let r2 : m ⊕ n → ℤ := Sum.elim 0 (Pi.single j0 1)
  have hr : r1 + r2 = Y (Sum.inl i0) := by
    ext (j | j)
    · simp [Y, r1, r2]
    · by_cases hj : j = j0 <;> simp [Y, r1, r2, E, hj, Pi.single_apply]
  have hY : Y = updateRow Y (Sum.inl i0) (r1 + r2) := by rw [hr, updateRow_eq_self]
  have h1 : updateRow Y (Sum.inl i0) r1 = fromBlocks X 0 F Z := by
    ext (i | i) (j | j)
    · by_cases hi : i = i0
      · subst hi; simp [Y, r1]
      · simp [Y, r1, updateRow_apply, hi]
    · by_cases hi : i = i0 <;> simp [Y, r1, E, updateRow_apply, hi]
    · simp [Y, updateRow_apply]
    · simp [Y, updateRow_apply]
  set Y2 := updateRow Y (Sum.inl i0) r2
  let s1 : m ⊕ n → ℤ := Sum.elim (Pi.single j1 1) 0
  let s2 : m ⊕ n → ℤ := Sum.elim 0 (Z i1)
  have hs : s1 + s2 = Y2 (Sum.inr i1) := by
    ext (j | j)
    · by_cases hj : j = j1 <;> simp [Y2, Y, s1, s2, F, hj, Pi.single_apply, updateRow_apply]
    · simp [Y2, Y, s1, s2, updateRow_apply]
  have hY2 : Y2 = updateRow Y2 (Sum.inr i1) (s1 + s2) := by rw [hs, updateRow_eq_self]
  have h22 : updateRow Y2 (Sum.inr i1) s2 = fromBlocks (updateRow X i0 0) E 0 Z := by
    ext (i | i) (j | j)
    · by_cases hi : i = i0 <;> simp [Y2, Y, r2, updateRow_apply, hi]
    · by_cases hi : i = i0
      · subst hi; by_cases hj : j = j0 <;> simp [Y2, Y, r2, E, updateRow_apply, Pi.single_apply, hj]
      · simp [Y2, Y, E, updateRow_apply, hi]
    · by_cases hi : i = i1 <;> simp [Y2, Y, s2, F, updateRow_apply, hi]
    · by_cases hi : i = i1
      · subst hi; simp [Y2, Y, s2, updateRow_apply]
      · simp [Y2, Y, updateRow_apply, hi]
  have h21 : (updateRow Y2 (Sum.inr i1) s1).submatrix
      (Equiv.swap (Sum.inl i0) (Sum.inr i1)) id =
      fromBlocks (updateRow X i0 (Pi.single j1 1)) 0 0 (updateRow Z i1 (Pi.single j0 1)) := by
    ext (i | i) (j | j)
    · by_cases hi : i = i0
      · subst hi; simp [Y2, Y, s1, updateRow_apply, Equiv.swap_apply_left, Pi.single_apply]
      · simp [Y2, Y, updateRow_apply, hi, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hi : i = i0
      · subst hi; simp [Y2, Y, s1, updateRow_apply, Equiv.swap_apply_left, Pi.single_apply]
      · simp [Y2, Y, E, updateRow_apply, hi, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hi : i = i1
      · subst hi; simp [Y2, Y, r2, updateRow_apply, Equiv.swap_apply_right, Pi.single_apply]
      · simp [Y2, Y, F, updateRow_apply, hi, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hi : i = i1
      · subst hi; simp [Y2, Y, r2, updateRow_apply, Equiv.swap_apply_right, Pi.single_apply]
      · simp [Y2, Y, updateRow_apply, hi, Equiv.swap_apply_of_ne_of_ne]
  have hsw : Equiv.Perm.sign (Equiv.swap (Sum.inl i0 : m ⊕ n) (Sum.inr i1)) = -1 :=
    Equiv.Perm.sign_swap (by simp)
  have e21 := congrArg det h21
  rw [det_permute, hsw, det_fromBlocks_zero₂₁] at e21
  rw [hY, det_updateRow_add, h1, det_fromBlocks_zero₁₂]
  change _ + Y2.det = _
  rw [hY2, det_updateRow_add, h22, det_fromBlocks_zero₂₁,
    det_eq_zero_of_row_eq_zero (A := updateRow X i0 0) i0 (fun j => by simp)]
  push_cast at e21
  linarith

end TU3

/-! ## Part 2 -/

open Matrix

namespace TU3

variable {a b c d : Type*}

/-- Left summand `(A e e; h⊤ 0 1)`. -/
def SL (A : Matrix a b ℤ) (e : a → ℤ) (h : b → ℤ) : Matrix (a ⊕ Fin 1) (b ⊕ Fin 2) ℤ :=
  fromBlocks A (of fun i _ => e i) (replicateRow (Fin 1) h) !![0, 1]

/-- Right summand `(0 1 f⊤; g g B)`. -/
def SR (f : d → ℤ) (g : c → ℤ) (B : Matrix c d ℤ) : Matrix (Fin 1 ⊕ c) (Fin 2 ⊕ d) ℤ :=
  fromBlocks !![0, 1] (replicateRow (Fin 1) f) (of fun i _ => g i) B

/-- The 3-sum `(A ef⊤; gh⊤ B)`. -/
def M3 (A : Matrix a b ℤ) (e : a → ℤ) (f : d → ℤ) (g : c → ℤ) (h : b → ℤ) (B : Matrix c d ℤ) :
    Matrix (a ⊕ c) (b ⊕ d) ℤ :=
  fromBlocks A (vecMulVec e f) (vecMulVec g h) B

theorem det_mem_of_tu {m n ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix m n ℤ}
    (hX : X.IsTotallyUnimodular) (r : ι → m) (s : ι → n) : (X.submatrix r s).det ∈ Sg :=
  (isTotallyUnimodular_iff_fintype X).1 hX ι r s

/-- The row-bordered `(P u; z⊤ t)` on `α ⊕ Unit`. -/
def bord {α : Type*} (P : Matrix α α ℤ) (u z : α → ℤ) (t : ℤ) : Matrix (α ⊕ Unit) (α ⊕ Unit) ℤ :=
  fromBlocks P (replicateCol Unit u) (replicateRow Unit z) (of fun _ _ => t)

theorem det_bord_one {α : Type*} [Fintype α] [DecidableEq α] (P : Matrix α α ℤ) (u z : α → ℤ) :
    (bord P u z 1).det = (bord P u z 0).det + P.det := by
  have hrow : bord P u z 1 = updateRow (bord P u z 0) (Sum.inr ())
      ((bord P u z 0) (Sum.inr ()) + Pi.single (Sum.inr ()) 1) := by
    ext (i | i) (j | j) <;> simp [bord, updateRow_apply, Pi.single_apply]
  have h2 : updateRow (bord P u z 0) (Sum.inr ()) (Pi.single (Sum.inr ()) 1) =
      fromBlocks P (replicateCol Unit u) 0 1 := by
    ext (i | i) (j | j) <;> simp [bord, updateRow_apply, Pi.single_apply]
  rw [hrow, det_updateRow_add, updateRow_eq_self, h2, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem det_bord_neg {α : Type*} [Fintype α] [DecidableEq α] (P : Matrix α α ℤ) (u z : α → ℤ) :
    (bord P u (-z) 0).det = -(bord P u z 0).det := by
  have hrow : bord P u (-z) 0 = updateRow (bord P u z 0) (Sum.inr ())
      ((-1 : ℤ) • (bord P u z 0) (Sum.inr ())) := by
    ext (i | i) (j | j) <;> simp [bord, updateRow_apply]
  rw [hrow, det_updateRow_smul, updateRow_eq_self]; ring

theorem det_bord_unit {α : Type*} [Fintype α] [DecidableEq α] (P : Matrix α α ℤ) (u z : α → ℤ) :
    (updateRow (bord P u z 0) (Sum.inr ()) (Pi.single (Sum.inr ()) 1)).det = P.det := by
  have h2 : updateRow (bord P u z 0) (Sum.inr ()) (Pi.single (Sum.inr ()) 1) =
      fromBlocks P (replicateCol Unit u) 0 1 := by
    ext (i | i) (j | j) <;> simp [bord, updateRow_apply, Pi.single_apply]
  rw [h2, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- The reindexing `(a ⊕ Unit) ⊕ (c ⊕ Unit) ≃ (a ⊕ c) ⊕ Fin 2` used for the bordered matrix. -/
def er (a c : Type*) : (a ⊕ Unit) ⊕ (c ⊕ Unit) ≃ (a ⊕ c) ⊕ Fin 2 where
  toFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr _) => .inr 1
    | .inr (.inl y) => .inl (.inr y)
    | .inr (.inr _) => .inr 0
  invFun
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr y) => .inr (.inl y)
    | .inr k => if k = 0 then .inr (.inr ()) else .inl (.inr ())
  left_inv := by rintro ((x | ⟨⟩) | (y | ⟨⟩)) <;> rfl
  right_inv := by
    rintro ((x | y) | k)
    · rfl
    · rfl
    · fin_cases k <;> rfl

variable [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c]

theorem bal (A : Matrix a a ℤ) (e h : a → ℤ) (f g : c → ℤ) (B : Matrix c c ℤ)
    (hL : (SL A e h).IsTotallyUnimodular) (hR : (SR f g B).IsTotallyUnimodular) :
    (M3 A e f g h B).det ∈ Sg := by
  let D : Matrix (a ⊕ c) (a ⊕ c) ℤ := fromBlocks A 0 0 B
  let U : Matrix (a ⊕ c) (Fin 2) ℤ := of fun i k =>
    Sum.elim (fun x => if k = 0 then e x else 0) (fun y => if k = 1 then g y else 0) i
  let C : Matrix (Fin 2) (a ⊕ c) ℤ := of fun k j =>
    -(if k = 0 then Sum.elim (fun _ => (0 : ℤ)) f j else Sum.elim h (fun _ => (0 : ℤ)) j)
  have hM : M3 A e f g h B = D - U * C := by
    ext (i | i) (j | j) <;> simp [M3, D, U, C, mul_apply, Fin.sum_univ_two, vecMulVec_apply]
  rw [hM, ← det_fromBlocks_one₂₂]
  set Yb := fromBlocks D U C 1
  let ec := (er a c).trans (Equiv.swap (Sum.inr 0) (Sum.inr 1))
  have hsub : Yb.submatrix (er a c) ec =
      fromBlocks (bord A e (-h) 0)
        (of fun i j => if i = (Sum.inr () : a ⊕ Unit) ∧ j = (Sum.inr () : c ⊕ Unit) then (1 : ℤ)
          else 0)
        (of fun i j => if i = (Sum.inr () : c ⊕ Unit) ∧ j = (Sum.inr () : a ⊕ Unit) then (1 : ℤ)
          else 0)
        (bord B g (-f) 0) := by
    ext ((i | ⟨⟩) | (i | ⟨⟩)) ((j | ⟨⟩) | (j | ⟨⟩)) <;>
      simp [Yb, D, U, C, bord, er, ec, Equiv.swap_apply_def]
  have hdet : (Yb.submatrix (er a c) ec).det = -Yb.det := by
    have : Yb.submatrix (er a c) ec =
        (Yb.submatrix id (Equiv.swap (Sum.inr 0) (Sum.inr 1))).submatrix (er a c) (er a c) := by
      ext i j; simp [ec]
    rw [this, det_submatrix_equiv_self, det_permute', Equiv.Perm.sign_swap (by simp)]
    simp
  rw [hsub, det_two_unit, det_bord_unit, det_bord_unit, det_bord_neg, det_bord_neg] at hdet
  -- the pieces
  have hA : A.det ∈ Sg := by
    have := det_mem_of_tu hL (Sum.inl : a → a ⊕ Fin 1) (Sum.inl : a → a ⊕ Fin 2)
    have e : (SL A e h).submatrix Sum.inl Sum.inl = A := by ext; simp [SL]
    rwa [e] at this
  have hB : B.det ∈ Sg := by
    have := det_mem_of_tu hR (Sum.inr : c → Fin 1 ⊕ c) (Sum.inr : c → Fin 2 ⊕ c)
    have e : (SR f g B).submatrix Sum.inr Sum.inr = B := by ext; simp [SR]
    rwa [e] at this
  have hx : (bord A e h 0).det ∈ Sg := by
    have := det_mem_of_tu hL (Sum.map id (fun _ => 0) : a ⊕ Unit → a ⊕ Fin 1)
      (Sum.map id (fun _ => 0) : a ⊕ Unit → a ⊕ Fin 2)
    convert this using 2
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [bord, SL]
  have hx1 : (bord A e h 1).det ∈ Sg := by
    have := det_mem_of_tu hL (Sum.map id (fun _ => 0) : a ⊕ Unit → a ⊕ Fin 1)
      (Sum.map id (fun _ => 1) : a ⊕ Unit → a ⊕ Fin 2)
    convert this using 2
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [bord, SL]
  have hy : (bord B g f 0).det ∈ Sg := by
    have := det_mem_of_tu hR (Sum.elim Sum.inr (fun _ => Sum.inl 0) : c ⊕ Unit → Fin 1 ⊕ c)
      (Sum.elim Sum.inr (fun _ => Sum.inl 0) : c ⊕ Unit → Fin 2 ⊕ c)
    convert this using 2
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [bord, SR]
  have hy1 : (bord B g f 1).det ∈ Sg := by
    have := det_mem_of_tu hR (Sum.elim Sum.inr (fun _ => Sum.inl 0) : c ⊕ Unit → Fin 1 ⊕ c)
      (Sum.elim Sum.inr (fun _ => Sum.inl 1) : c ⊕ Unit → Fin 2 ⊕ c)
    convert this using 2
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [bord, SR]
  rw [det_bord_one] at hx1 hy1
  have := key_arith hA hB hx hy hx1 hy1
  have e1 : Yb.det = A.det * B.det - (bord A e h 0).det * (bord B g f 0).det := by linarith
  rw [e1]; exact this

end TU3

/-! ## Part 3 -/

open Matrix

namespace TU3

variable {a b c d : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

theorem ker_zero (A : Matrix a b ℤ) (e : a → ℤ) (f : d → ℤ) (g : c → ℤ) (h : b → ℤ)
    (B : Matrix c d ℤ) {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ a ⊕ c) (τ : ι ≃ b ⊕ d)
    (x : b → ℤ) (hx : x ≠ 0) (hA : A *ᵥ x = 0) (hh : h ⬝ᵥ x = 0) :
    ((M3 A e f g h B).submatrix σ τ).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨fun i => Sum.elim x (fun _ => 0) (τ i), ?_, ?_⟩
  · intro hz; apply hx; ext j
    have := congrFun hz (τ.symm (Sum.inl j)); simpa using this
  · ext i
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply]
    rw [Equiv.sum_comp τ (fun k => M3 A e f g h B (σ i) k * Sum.elim x (fun _ => 0) k),
      Fintype.sum_sum_type]
    rcases hσ : σ i with r | r
    · have := congrFun hA r
      simpa [M3, mulVec, dotProduct] using this
    · simp only [M3, fromBlocks_apply₂₁, fromBlocks_apply₂₂, vecMulVec_apply, Sum.elim_inl,
        Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      simp only [dotProduct] at hh
      rw [show ∑ j, g r * h j * x j = g r * ∑ j, h j * x j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), hh, mul_zero]

theorem wide (A : Matrix a b ℤ) (e : a → ℤ) (f : d → ℤ) (g : c → ℤ) (h : b → ℤ)
    (B : Matrix c d ℤ) (hL : (SL A e h).IsTotallyUnimodular) (hR : (SR f g B).IsTotallyUnimodular)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ a ⊕ c) (τ : ι ≃ b ⊕ d)
    (hlt : Fintype.card a < Fintype.card b) :
    ((M3 A e f g h B).submatrix σ τ).det ∈ Sg := by
  have hcard : Fintype.card a + Fintype.card c = Fintype.card b + Fintype.card d := by
    have h1 := Fintype.card_congr σ; have h2 := Fintype.card_congr τ
    simp only [Fintype.card_sum] at h1 h2; omega
  by_cases hcase : Fintype.card b = Fintype.card a + 1
  · obtain ε : a ⊕ Unit ≃ b := Fintype.equivOfCardEq (by simp [hcase])
    let Kq : Matrix (a ⊕ Unit) (a ⊕ Unit) ℤ := of fun r k =>
      Sum.elim (fun i => A i (ε k)) (fun _ => h (ε k)) r
    by_cases hK : Kq.det = 0
    · obtain ⟨v, hv, hKv⟩ := exists_mulVec_eq_zero_iff.2 hK
      rw [ker_zero A e f g h B σ τ (v ∘ ε.symm) ?_ ?_ ?_]
      · exact ⟨0, rfl⟩
      · intro h0; apply hv; ext k
        have := congrFun h0 (ε k); simpa using this
      · ext i
        have := congrFun hKv (Sum.inl i)
        simp only [mulVec, dotProduct, Kq, of_apply, Sum.elim_inl, Pi.zero_apply] at this ⊢
        rw [← this, ← Equiv.sum_comp ε]; simp
      · have := congrFun hKv (Sum.inr ())
        simp only [mulVec, dotProduct, Kq, of_apply, Sum.elim_inr, Pi.zero_apply] at this ⊢
        rw [← this, ← Equiv.sum_comp ε]; simp
    · -- the adjugate argument
      have hKS : Kq.det ∈ Sg := by
        have := det_mem_of_tu hL (Sum.map id (fun _ => 0) : a ⊕ Unit → a ⊕ Fin 1) (Sum.inl ∘ ε)
        convert this using 2
        ext (i | i) k <;> simp [Kq, SL]
      obtain lm : Unit ⊕ d ≃ c := Fintype.equivOfCardEq (by simp; omega)
      let G : Matrix (Unit ⊕ d) (Unit ⊕ d) ℤ := of fun r s =>
        Sum.elim (fun _ => g (lm r)) (fun j => B (lm r) j) s
      have hGS : G.det ∈ Sg := by
        have := det_mem_of_tu hR (Sum.inr ∘ lm) (Sum.map (fun _ => (0 : Fin 2)) id)
        convert this using 2
        ext r (s | s) <;> simp [G, SR]
      let RR : (a ⊕ Unit) ⊕ d ≃ a ⊕ c :=
        (Equiv.sumAssoc a Unit d).trans (Equiv.sumCongr (Equiv.refl a) lm)
      let CC : (a ⊕ Unit) ⊕ d ≃ b ⊕ d := Equiv.sumCongr ε (Equiv.refl d)
      let M1 := (M3 A e f g h B).submatrix RR CC
      have hsub : (M3 A e f g h B).submatrix σ τ = M1.submatrix (σ.trans RR.symm)
          (τ.trans CC.symm) := by ext i j; simp [M1]
      rw [hsub]
      apply Sg_of_det_submatrix_equivs
      -- det M1 = det Kq * det G
      set δ := Kq.det
      let w : a ⊕ Unit → ℤ := Sum.elim (fun _ => 1) (fun _ => g (lm (Sum.inl ())))
      let gd : d → ℤ := fun j => g (lm (Sum.inr j))
      have hM1 : M1 = fromBlocks (diagonal w * Kq) (of fun r j => M1 (Sum.inl r) (Sum.inr j))
          (vecMulVec gd (Kq (Sum.inr ()))) (of fun i j => M1 (Sum.inr i) (Sum.inr j)) := by
        ext ((i | ⟨⟩) | i) ((k | ⟨⟩) | k) <;>
          simp [M1, RR, CC, M3, Kq, w, gd, diagonal, mul_apply, vecMulVec_apply,
            fromBlocks_apply₁₁] <;> ring
      let Q : Matrix ((a ⊕ Unit) ⊕ d) ((a ⊕ Unit) ⊕ d) ℤ := fromBlocks (adjugate Kq) 0 0 1
      have hKadj : Kq * adjugate Kq = δ • (1 : Matrix (a ⊕ Unit) (a ⊕ Unit) ℤ) :=
        mul_adjugate Kq
      have hrow : Kq (Sum.inr ()) ᵥ* adjugate Kq = δ • (Pi.single (Sum.inr ()) (1 : ℤ) : a ⊕ Unit → ℤ) := by
        have := congrFun (congrArg (fun X => X (Sum.inr ())) hKadj)
        ext k; have := this k
        simp only [mul_apply, vecMul, dotProduct] at this ⊢
        rw [this]; simp [Pi.single_apply, one_apply, eq_comm]
      let T := M1 * Q
      have hT : T = fromBlocks (δ • diagonal w) (of fun r j => M1 (Sum.inl r) (Sum.inr j))
          (of fun j k => gd j * (δ • (Pi.single (Sum.inr ()) (1 : ℤ) : a ⊕ Unit → ℤ)) k)
          (of fun i j => M1 (Sum.inr i) (Sum.inr j)) := by
        simp only [T, Q]
        rw [hM1, fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
        congr 1
        · rw [Matrix.mul_assoc, hKadj, Matrix.mul_smul, Matrix.mul_one]
        · ext j k
          simp only [mul_apply, vecMulVec_apply, of_apply, mul_assoc, ← Finset.mul_sum]
          congr 1
          have := congrFun hrow k
          simpa [vecMul, dotProduct] using this
      have hdetT : T.det = M1.det * δ ^ Fintype.card a := by
        simp only [T, Q, det_mul, det_fromBlocks_zero₂₁, det_adjugate, det_one, mul_one]
        rw [Fintype.card_sum, Fintype.card_unit, Nat.add_sub_cancel]
      -- reassociate T
      let SA := (Equiv.sumAssoc a Unit d)
      let G' : Matrix (Unit ⊕ d) (Unit ⊕ d) ℤ := G * diagonal (Sum.elim (fun _ => δ) (fun _ => 1))
      have hT' : T.submatrix SA.symm SA.symm =
          fromBlocks (diagonal (fun _ : a => δ)) (of fun i r => T (Sum.inl (Sum.inl i)) (SA.symm (Sum.inr r)))
            0 G' := by
        rw [hT, show δ • diagonal w = diagonal (fun r => δ * w r) by
          ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> simp]
        ext i j
        rcases i with i | (⟨⟩ | i) <;> rcases j with j | (⟨⟩ | j) <;>
          simp [SA, G', G, w, gd, mul_diagonal, diagonal_apply, one_apply, Pi.single_apply, M1, RR, CC, M3, mul_comm]
      have hdetT' : T.det = δ ^ Fintype.card a * (G.det * δ) := by
        rw [← det_submatrix_equiv_self SA.symm T, hT', det_fromBlocks_zero₂₁, det_diagonal,
          Finset.prod_const, Finset.card_univ]
        simp [G', det_mul, det_diagonal]
      have hne : δ ^ Fintype.card a ≠ 0 := pow_ne_zero _ hK
      have : M1.det = G.det * δ := by
        have := hdetT.symm.trans hdetT'
        rw [mul_comm (δ ^ _)] at this
        exact mul_right_cancel₀ hne this
      rw [this]; exact Sg_mul hGS hKS
  · -- at least two more columns on the left: a kernel vector exists
    have hp : 1 ≤ Fintype.card b - Fintype.card a - 1 := by omega
    obtain ε : (a ⊕ Unit) ⊕ Fin (Fintype.card b - Fintype.card a - 1) ≃ b :=
      Fintype.equivOfCardEq (by simp; omega)
    let Kp : Matrix ((a ⊕ Unit) ⊕ Fin (Fintype.card b - Fintype.card a - 1))
        ((a ⊕ Unit) ⊕ Fin (Fintype.card b - Fintype.card a - 1)) ℤ := of fun r k =>
      Sum.elim (Sum.elim (fun i => A i (ε k)) (fun _ => h (ε k))) (fun _ => 0) r
    have hK : Kp.det = 0 := det_eq_zero_of_row_eq_zero (Sum.inr ⟨0, hp⟩) (fun j => by simp [Kp])
    obtain ⟨v, hv, hKv⟩ := exists_mulVec_eq_zero_iff.2 hK
    rw [ker_zero A e f g h B σ τ (v ∘ ε.symm) ?_ ?_ ?_]
    · exact ⟨0, rfl⟩
    · intro h0; apply hv; ext k
      have := congrFun h0 (ε k); simpa using this
    · ext i
      have := congrFun hKv (Sum.inl (Sum.inl i))
      simp only [mulVec, dotProduct, Kp, of_apply, Sum.elim_inl, Pi.zero_apply] at this ⊢
      rw [← this, ← Equiv.sum_comp ε]; simp
    · have := congrFun hKv (Sum.inl (Sum.inr ()))
      simp only [mulVec, dotProduct, Kp, of_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply] at this ⊢
      rw [← this, ← Equiv.sum_comp ε]; simp

end TU3

/-! ## Part 4 -/

open Matrix

namespace TU3

variable {a b c d : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

theorem SL_swap (f : d → ℤ) (g : c → ℤ) (B : Matrix c d ℤ) :
    SL B g f = (SR f g B).submatrix Sum.swap Sum.swap := by
  ext (i | i) (j | j) <;> simp [SL, SR]

theorem SR_swap (A : Matrix a b ℤ) (e : a → ℤ) (h : b → ℤ) :
    SR h e A = (SL A e h).submatrix Sum.swap Sum.swap := by
  ext (i | i) (j | j) <;> simp [SL, SR]

theorem core (A : Matrix a b ℤ) (e : a → ℤ) (f : d → ℤ) (g : c → ℤ) (h : b → ℤ)
    (B : Matrix c d ℤ) (hL : (SL A e h).IsTotallyUnimodular) (hR : (SR f g B).IsTotallyUnimodular)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ a ⊕ c) (τ : ι ≃ b ⊕ d) :
    ((M3 A e f g h B).submatrix σ τ).det ∈ Sg := by
  have hcard : Fintype.card a + Fintype.card c = Fintype.card b + Fintype.card d := by
    rw [← Fintype.card_sum, ← Fintype.card_sum, ← Fintype.card_congr σ, Fintype.card_congr τ]
  rcases lt_trichotomy (Fintype.card a) (Fintype.card b) with hlt | heq | hgt
  · exact wide A e f g h B hL hR σ τ hlt
  · obtain ea : b ≃ a := Fintype.equivOfCardEq heq.symm
    obtain ec : d ≃ c := Fintype.equivOfCardEq (by omega)
    have hL' : (SL (A.submatrix id ea.symm) e (h ∘ ea.symm)).IsTotallyUnimodular := by
      have := hL.submatrix id (Sum.map ea.symm id)
      convert this using 1
      ext (i | i) (j | j) <;> simp [SL]
    have hR' : (SR (f ∘ ec.symm) g (B.submatrix id ec.symm)).IsTotallyUnimodular := by
      have := hR.submatrix id (Sum.map id ec.symm)
      convert this using 1
      ext (i | i) (j | j) <;> simp [SR]
    have hb := bal _ _ _ _ _ _ hL' hR'
    have : (M3 A e f g h B).submatrix σ τ =
        (M3 (A.submatrix id ea.symm) e (f ∘ ec.symm) g (h ∘ ea.symm) (B.submatrix id ec.symm)).submatrix
          σ (τ.trans (Equiv.sumCongr ea ec)) := by
      ext i j
      rcases hσ : σ i with x | x <;> rcases hτ : τ j with y | y <;> simp [M3, hσ, hτ, vecMulVec_apply]
    rw [this]
    exact Sg_of_det_submatrix_equivs σ (τ.trans (Equiv.sumCongr ea ec)) _ hb
  · have hL' : (SL B g f).IsTotallyUnimodular := by rw [SL_swap]; exact hR.submatrix _ _
    have hR' : (SR h e A).IsTotallyUnimodular := by rw [SR_swap]; exact hL.submatrix _ _
    have hw := wide B g h e f A hL' hR' (σ.trans (Equiv.sumComm a c)) (τ.trans (Equiv.sumComm b d))
      (by omega)
    have : (M3 A e f g h B).submatrix σ τ =
        (M3 B g h e f A).submatrix (σ.trans (Equiv.sumComm a c)) (τ.trans (Equiv.sumComm b d)) := by
      ext i j
      rcases hσ : σ i with x | x <;> rcases hτ : τ j with y | y <;>
        simp [M3, hσ, hτ, mul_comm]
    rw [this]; exact hw

theorem tu_M3 (A : Matrix a b ℤ) (e : a → ℤ) (f : d → ℤ) (g : c → ℤ) (h : b → ℤ)
    (B : Matrix c d ℤ) (hL : (SL A e h).IsTotallyUnimodular) (hR : (SR f g B).IsTotallyUnimodular) :
    (M3 A e f g h B).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k r s
  let P : Fin k → Prop := fun i => (r i).isLeft = true
  let Q : Fin k → Prop := fun j => (s j).isLeft = true
  have hr1 : ∀ i (hi : P i), r i = Sum.inl ((r i).getLeft hi) := fun i hi => (Sum.inl_getLeft _ hi).symm
  have hr2 : ∀ i (hi : ¬ P i), r i = Sum.inr ((r i).getRight (by simpa [P] using hi)) :=
    fun i hi => (Sum.inr_getRight _ _).symm
  have hs1 : ∀ j (hj : Q j), s j = Sum.inl ((s j).getLeft hj) := fun j hj => (Sum.inl_getLeft _ hj).symm
  have hs2 : ∀ j (hj : ¬ Q j), s j = Sum.inr ((s j).getRight (by simpa [Q] using hj)) :=
    fun j hj => (Sum.inr_getRight _ _).symm
  let ra : {i // P i} → a := fun i => (r i.1).getLeft i.2
  let rc : {i // ¬ P i} → c := fun i => (r i.1).getRight (by simpa [P] using i.2)
  let sb : {j // Q j} → b := fun j => (s j.1).getLeft j.2
  let sd : {j // ¬ Q j} → d := fun j => (s j.1).getRight (by simpa [Q] using j.2)
  have hL' := hL.submatrix (Sum.map ra id) (Sum.map sb id)
  have hR' := hR.submatrix (Sum.map id rc) (Sum.map id sd)
  have eL : (SL A e h).submatrix (Sum.map ra id) (Sum.map sb id) =
      SL (A.submatrix ra sb) (e ∘ ra) (h ∘ sb) := by
    ext (i | i) (j | j) <;> simp [SL]
  have eR : (SR f g B).submatrix (Sum.map id rc) (Sum.map id sd) =
      SR (f ∘ sd) (g ∘ rc) (B.submatrix rc sd) := by
    ext (i | i) (j | j) <;> simp [SR]
  rw [eL] at hL'; rw [eR] at hR'
  have hc := core _ _ _ _ _ _ hL' hR' (Equiv.sumCompl P).symm (Equiv.sumCompl Q).symm
  have : (M3 A e f g h B).submatrix r s =
      (M3 (A.submatrix ra sb) (e ∘ ra) (f ∘ sd) (g ∘ rc) (h ∘ sb) (B.submatrix rc sd)).submatrix
        (Equiv.sumCompl P).symm (Equiv.sumCompl Q).symm := by
    ext i j
    rw [submatrix_apply, submatrix_apply]
    by_cases hi : P i <;> by_cases hj : Q j
    · rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCompl_symm_apply_of_pos hj]
      obtain ⟨x, hx⟩ := Sum.isLeft_iff.mp hi
      obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp hj
      simp [M3, ra, sb, hx, hy]
    · rw [Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCompl_symm_apply_of_neg hj]
      obtain ⟨x, hx⟩ := Sum.isLeft_iff.mp hi
      obtain ⟨y, hy⟩ := Sum.isRight_iff.mp (by simpa [Q] using hj)
      simp [M3, ra, sd, hx, hy, vecMulVec_apply]
    · rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCompl_symm_apply_of_pos hj]
      obtain ⟨x, hx⟩ := Sum.isRight_iff.mp (by simpa [P] using hi)
      obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp hj
      simp [M3, rc, sb, hx, hy, vecMulVec_apply]
    · rw [Equiv.sumCompl_symm_apply_of_neg hi, Equiv.sumCompl_symm_apply_of_neg hj]
      obtain ⟨x, hx⟩ := Sum.isRight_iff.mp (by simpa [P] using hi)
      obtain ⟨y, hy⟩ := Sum.isRight_iff.mp (by simpa [Q] using hj)
      simp [M3, rc, sd, hx, hy]
  rw [this]; exact hc

end TU3

/-! ## Part 5 -/

open Matrix

namespace TU3

/-- Laplace expansion along row 0, with list sums (kernel-reducible). -/
def detF : (n : ℕ) → (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, M => (List.ofFn fun j : Fin (n + 1) =>
      (-1) ^ (j : ℕ) * M 0 j * detF n (fun i k => M i.succ (j.succAbove k))).sum

theorem detF_eq : ∀ (n : ℕ) (M : Fin n → Fin n → ℤ), detF n M = (Matrix.of M).det
  | 0, M => by simp [detF]
  | n + 1, M => by
    rw [det_succ_row_zero, detF, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [detF_eq n]
    rfl

def S5 : Fin 5 → Fin 4 → ℤ :=
  ![![0, 1, 1, 1], ![1, 1, 1, 1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 1]]

def good (x : ℤ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

instance : DecidablePred good := fun x => by unfold good; infer_instance

theorem chk1 : ∀ a0 : Fin 5, ∀ b0 : Fin 4,
    good (detF 1 (fun i j => S5 (![a0] i) (![b0] j))) := by decide +kernel

theorem chk2 : ∀ a0 a1 : Fin 5, a0 < a1 → ∀ b0 b1 : Fin 4, b0 < b1 →
    good (detF 2 (fun i j => S5 (![a0, a1] i) (![b0, b1] j))) := by decide +kernel

theorem chk3 : ∀ a0 a1 a2 : Fin 5, a0 < a1 → a1 < a2 → ∀ b0 b1 b2 : Fin 4, b0 < b1 → b1 < b2 →
    good (detF 3 (fun i j => S5 (![a0, a1, a2] i) (![b0, b1, b2] j))) := by decide +kernel

theorem chk4 : ∀ a0 a1 a2 a3 : Fin 5, a0 < a1 → a1 < a2 → a2 < a3 →
    ∀ b0 b1 b2 b3 : Fin 4, b0 < b1 → b1 < b2 → b2 < b3 →
    good (detF 4 (fun i j => S5 (![a0, a1, a2, a3] i) (![b0, b1, b2, b3] j))) := by decide +kernel

theorem Sg_of_good {x : ℤ} (h : good x) : x ∈ Sg := mem_Sg.2 h

theorem S5_sm : ∀ (k : ℕ) (f : Fin k → Fin 5) (g : Fin k → Fin 4), StrictMono f → StrictMono g →
    k ≤ 4 → ((Matrix.of S5).submatrix f g).det ∈ Sg
  | 0, f, g, _, _, _ => by simp; exact ⟨1, rfl⟩
  | 1, f, g, _, _, _ => by
    have e : (Matrix.of S5).submatrix f g = Matrix.of (fun i j => S5 (![f 0] i) (![g 0] j)) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [e, ← detF_eq]; exact Sg_of_good (chk1 _ _)
  | 2, f, g, hf, hg, _ => by
    have e : (Matrix.of S5).submatrix f g =
        Matrix.of (fun i j => S5 (![f 0, f 1] i) (![g 0, g 1] j)) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [e, ← detF_eq]
    exact Sg_of_good (chk2 _ _ (hf (by decide)) _ _ (hg (by decide)))
  | 3, f, g, hf, hg, _ => by
    have e : (Matrix.of S5).submatrix f g =
        Matrix.of (fun i j => S5 (![f 0, f 1, f 2] i) (![g 0, g 1, g 2] j)) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [e, ← detF_eq]
    exact Sg_of_good (chk3 _ _ _ (hf (by decide)) (hf (by decide)) _ _ _ (hg (by decide))
      (hg (by decide)))
  | 4, f, g, hf, hg, _ => by
    have e : (Matrix.of S5).submatrix f g =
        Matrix.of (fun i j => S5 (![f 0, f 1, f 2, f 3] i) (![g 0, g 1, g 2, g 3] j)) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [e, ← detF_eq]
    exact Sg_of_good (chk4 _ _ _ _ (hf (by decide)) (hf (by decide)) (hf (by decide)) _ _ _ _
      (hg (by decide)) (hg (by decide)) (hg (by decide)))
  | k + 5, _, _, _, _, h => by omega

theorem S5_tu : (Matrix.of S5).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k f g
  by_cases hf : Function.Injective f
  swap
  · simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    rw [det_zero_of_row_eq hne (by ext l; simp [hij])]
    exact ⟨0, rfl⟩
  by_cases hg : Function.Injective g
  swap
  · simp only [Function.Injective, not_forall] at hg
    obtain ⟨i, j, hij, hne⟩ := hg
    rw [det_zero_of_column_eq hne (by intro l; simp [hij])]
    exact ⟨0, rfl⟩
  have hk : k ≤ 4 := by simpa using Fintype.card_le_of_injective g hg
  let σ := Tuple.sort f
  let τ := Tuple.sort g
  have hf' : StrictMono (f ∘ σ) := (Tuple.monotone_sort f).strictMono_of_injective (hf.comp σ.injective)
  have hg' : StrictMono (g ∘ τ) := (Tuple.monotone_sort g).strictMono_of_injective (hg.comp τ.injective)
  have h1 := S5_sm k _ _ hf' hg' hk
  have h2 := Sg_of_det_submatrix_equivs σ.symm τ.symm _ h1
  have e : ((Matrix.of S5).submatrix (f ∘ σ) (g ∘ τ)).submatrix σ.symm τ.symm =
      (Matrix.of S5).submatrix f g := by
    ext i j; simp
  rw [e] at h2; exact h2

end TU3

/-! ## Part 6 -/

open Matrix CongruencyTU

namespace TU3

theorem final (F : Form1) (hF : F.Valid) :
    (Matrix.fromRows (sum3 F.A F.e F.f F.g F.h F.B)
      (Matrix.of fun (i : Fin 3) (j : Fin F.nA ⊕ Fin F.nB) =>
        Sum.elim (fun a => if i = 1 then 0 else F.h a) (fun b => if i = 2 then 0 else F.f b) j)
      ).IsTotallyUnimodular := by
  obtain ⟨hL, hR, -, -⟩ := hF
  have hL' : (SL F.A F.e F.h).IsTotallyUnimodular := hL
  have hR' : (SR F.f F.g F.B).IsTotallyUnimodular := hR
  let g' : Fin F.kB ⊕ Fin 3 → ℤ := Sum.elim F.g ![1, 0, 1]
  let B' : Matrix (Fin F.kB ⊕ Fin 3) (Fin F.nB) ℤ := fromRows F.B (Matrix.of ![F.f, F.f, 0])
  let X : Matrix (Fin 1 ⊕ Fin 3) (Fin 2) ℤ := Sum.elim ![![0, 1]] ![![1, 1], ![0, 0], ![1, 1]]
  let ee : Fin 1 ⊕ Fin 3 → ℤ := Sum.elim ![1] ![1, 1, 0]
  let dd : Fin 2 → ℤ := ![1, 1]
  have hX : (SL X ee dd).IsTotallyUnimodular := by
    have := S5_tu.submatrix
      (Sum.elim (Sum.elim (fun _ => (0 : Fin 5)) (fun k : Fin 3 => k.succ.castSucc)) (fun _ => (4 : Fin 5)) :
        (Fin 1 ⊕ Fin 3) ⊕ Fin 1 → Fin 5)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
    convert this using 1
    ext ((i | i) | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have hR2 : (SR F.f g' B').IsTotallyUnimodular := by
    have := (tu_M3 X ee F.f F.g dd F.B hX hR').submatrix
      (Sum.elim (fun u => Sum.inl (Sum.inl u)) (Sum.elim Sum.inr (fun k => Sum.inl (Sum.inr k))) :
        Fin 1 ⊕ (Fin F.kB ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) ⊕ Fin F.kB) id
    convert this using 1
    ext (i | (i | i)) (j | j)
    · fin_cases i; fin_cases j <;> rfl
    · fin_cases i; simp [SR, M3, ee, vecMulVec_apply]
    · fin_cases j <;> simp [SR, M3, g', dd, vecMulVec_apply]
    · simp [SR, M3, B']
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> simp [SR, M3, B', ee, vecMulVec_apply]
  have hN := (tu_M3 F.A F.e F.f g' F.h B' hL' hR2).submatrix (Equiv.sumAssoc _ _ _) id
  convert hN using 1
  ext ((i | i) | i) (j | j)
  · simp [sum3, M3]
  · simp [sum3, M3]
  · simp [sum3, M3, g', vecMulVec_apply]
  · simp [sum3, M3, B']
  · fin_cases i <;> simp [M3, g', vecMulVec_apply]
  · fin_cases i <;> simp [M3, B']

end TU3


open CongruencyTU

theorem solution (F : Form1) (hF : F.Valid) :
    (Matrix.fromRows (sum3 F.A F.e F.f F.g F.h F.B)
      (Matrix.of fun (i : Fin 3) (j : Fin F.nA ⊕ Fin F.nB) =>
        Sum.elim (fun a => if i = 1 then 0 else F.h a) (fun b => if i = 2 then 0 else F.f b) j)
      ).IsTotallyUnimodular :=
  TU3.final F hF
