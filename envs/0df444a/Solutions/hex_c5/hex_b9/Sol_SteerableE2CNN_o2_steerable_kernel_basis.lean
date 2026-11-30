-- Prove2me | solution 1 for SteerableE2CNN.o2_steerable_kernel_basis
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:22:40.858673+00:00
-- url     : https://prove2.me/submissions/40c9eeed-5bc5-4534-9625-819fa554e9f3

import Mathlib
import Definitions.hex_58.hex_dc.Def_SteerableE2CNN_Basic

open Matrix MeasureTheory

namespace SteerableE2CNN

theorem _root_.solution (l l' : O2IrrepLabel)
    (κ : Plane → Matrix (Fin (o2Dim l)) (Fin (o2Dim l')) ℝ) :
    (KernelConstraint (fun g : ℝ × ℤˣ => o2Elem g.1 g.2) (fun g => o2Irrep l g.1 g.2)
        (fun g => o2Irrep l' g.1 g.2) κ ↔
      ∃ w : Fin (o2BasisCard l l') → ℝ → ℝ,
        (∀ b, o2BasisFreq l l' b ≠ 0 → w b 0 = 0) ∧
        ∀ r : ℝ, 0 ≤ r → ∀ φ : ℝ, κ (polar r φ) = ∑ b, w b r • o2Basis l l' b φ) ∧
    LinearIndependent ℝ (o2Basis l l') := by
  classical
  have cover (x : Plane) : ∃ r : ℝ, 0 ≤ r ∧ ∃ φ, x = polar r φ := by
    let z : ℂ := ⟨x 0, x 1⟩
    refine ⟨‖z‖, norm_nonneg _, z.arg, ?_⟩
    funext i
    fin_cases i
    · exact (Complex.norm_mul_cos_arg z).symm
    · exact (Complex.norm_mul_sin_arg z).symm
  have act (t r p : ℝ) : rotMat t *ᵥ polar r p = polar r (t+p) := by
    funext i
    fin_cases i <;> simp [rotMat, polar, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add] <;> ring
  have reflected (t r p : ℝ) (s : ℤˣ) :
      o2Elem t s *ᵥ polar r p = polar r (t + ((s : ℤ) : ℝ)*p) := by
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      funext i <;> fin_cases i <;>
      norm_num [o2Elem, rotMat, flipMat, polar, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
  have invrot (t : ℝ) : (rotMat t)⁻¹ = rotMat (-t) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  have rotzero : rotMat 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.one_apply]
  have invflip (s : ℤˣ) : (flipMat s)⁻¹ = flipMat s := by
    apply Matrix.inv_eq_left_inv
    rcases Int.units_eq_one_or s with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  constructor
  swap
  · obtain ⟨i,m,hi⟩ := l
    obtain ⟨j,n,hj⟩ := l'
    cases m <;> cases n <;> fin_cases i <;> fin_cases j
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 1 → ℝ at c
      change Fin 1 at i
      erw [Fin.sum_univ_one] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (0 : Fin 1)) h
      change c 0 * _ = 0 at e00
      norm_num [o2BasisCard, o2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00
      fin_cases i
      · change c 0 = 0
        linarith only [e00]
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      exact Fin.elim0 i
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      exact Fin.elim0 i
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 1 → ℝ at c
      change Fin 1 at i
      erw [Fin.sum_univ_one] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (0 : Fin 1)) h
      change c 0 * _ = 0 at e00
      norm_num [o2BasisCard, o2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00
      fin_cases i
      · change c 0 = 0
        linarith only [e00]
    · first | rcases hi with h | h <;> contradiction | rcases hj with h | h <;> contradiction
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 1 → ℝ at c
      change Fin 1 at i
      erw [Fin.sum_univ_one] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (0 : Fin 2)) h
      change c 0 * _ = 0 at e00
      have e01 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (1 : Fin 2)) h
      change c 0 * _ = 0 at e01
      norm_num [o2BasisCard, o2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00 e01
      fin_cases i
      · change c 0 = 0
        linarith only [e00, e01]
    · first | rcases hi with h | h <;> contradiction | rcases hj with h | h <;> contradiction
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 1 → ℝ at c
      change Fin 1 at i
      erw [Fin.sum_univ_one] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (0 : Fin 2)) h
      change c 0 * _ = 0 at e00
      have e01 := congrArg (fun F => F (0 : ℝ) (0 : Fin 1) (1 : Fin 2)) h
      change c 0 * _ = 0 at e01
      norm_num [o2BasisCard, o2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00 e01
      fin_cases i
      · change c 0 = 0
        linarith only [e00, e01]
    · first | rcases hi with h | h <;> contradiction | rcases hj with h | h <;> contradiction
    · first | rcases hi with h | h <;> contradiction | rcases hj with h | h <;> contradiction
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 1 → ℝ at c
      change Fin 1 at i
      erw [Fin.sum_univ_one] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 2) (0 : Fin 1)) h
      change c 0 * _ = 0 at e00
      have e10 := congrArg (fun F => F (0 : ℝ) (1 : Fin 2) (0 : Fin 1)) h
      change c 0 * _ = 0 at e10
      norm_num [o2BasisCard, o2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00 e10
      fin_cases i
      · change c 0 = 0
        linarith only [e00, e10]
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 1 → ℝ at c
      change Fin 1 at i
      erw [Fin.sum_univ_one] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 2) (0 : Fin 1)) h
      change c 0 * _ = 0 at e00
      have e10 := congrArg (fun F => F (0 : ℝ) (1 : Fin 2) (0 : Fin 1)) h
      change c 0 * _ = 0 at e10
      norm_num [o2BasisCard, o2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00 e10
      fin_cases i
      · change c 0 = 0
        linarith only [e00, e10]
    · first | rcases hi with h | h <;> contradiction | rcases hj with h | h <;> contradiction
    · first | rcases hi with h | h <;> contradiction | rcases hj with h | h <;> contradiction
    · first | rcases hi with h | h <;> contradiction | rcases hj with h | h <;> contradiction
    ·
      rw [Fintype.linearIndependent_iff]
      intro c h i
      change Fin 2 → ℝ at c
      change Fin 2 at i
      erw [Fin.sum_univ_two] at h
      have e00 := congrArg (fun F => F (0 : ℝ) (0 : Fin 2) (0 : Fin 2)) h
      change c 0 * _ + c 1 * _ = 0 at e00
      have e01 := congrArg (fun F => F (0 : ℝ) (0 : Fin 2) (1 : Fin 2)) h
      change c 0 * _ + c 1 * _ = 0 at e01
      have e10 := congrArg (fun F => F (0 : ℝ) (1 : Fin 2) (0 : Fin 2)) h
      change c 0 * _ + c 1 * _ = 0 at e10
      have e11 := congrArg (fun F => F (0 : ℝ) (1 : Fin 2) (1 : Fin 2)) h
      change c 0 * _ + c 1 * _ = 0 at e11
      norm_num [o2BasisCard, o2Basis, Fin.sum_univ_succ, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.smul_apply, Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply] at e00 e01 e10 e11
      fin_cases i
      · change c 0 = 0
        linarith only [e00, e01, e10, e11]
      · change c 1 = 0
        linarith only [e00, e01, e10, e11]
  · obtain ⟨i,m,hi⟩ := l
    obtain ⟨j,n,hj⟩ := l'
    cases m <;> cases n
    case zero.zero =>
      change Plane → Matrix (Fin 1) (Fin 1) ℝ at κ
      have scalar (i : Fin 2) (s : ℤˣ) :
          (!![((s : ℤ) : ℝ) ^ (i : ℕ)] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ =
          !![((s : ℤ) : ℝ) ^ (i : ℕ)] := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;>
          ext u v <;> fin_cases u <;> fin_cases v <;>
          norm_num [Matrix.inv_subsingleton, Matrix.diagonal_apply, Ring.inverse_eq_inv]
      let f (i : Fin 2) (s : ℤˣ) : Matrix (Fin 1) (Fin 1) ℝ := !![((s : ℤ) : ℝ) ^ (i : ℕ)]
      have eqact (u : Fin 2) (s : ℤˣ) (A : Matrix (Fin 1) (Fin 1) ℝ) :
          f u s * A * (f u s)⁻¹ = A := by
        rw [show (f u s)⁻¹ = f u s from scalar u s]
        rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases u <;>
          ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [f, Matrix.mul_apply, Matrix.vecMul, dotProduct]
      have idact (A : Matrix (Fin 1) (Fin 1) ℝ) : f i 1 * A * (f j 1)⁻¹ = A := by
        have hid : f j 1 = f i 1 := by simp [f]
        rw [hid, eqact]
      by_cases eq : i = j
      · subst j
        constructor
        · intro h
          refine ⟨fun _ r => κ (polar r 0) (0 : Fin 1) (0 : Fin 1), ?_, ?_⟩
          · simp [o2BasisFreq]
          · intro r hr p
            have e := h (p,1) (polar r 0)
            rw [reflected] at e
            change κ _ = f i 1 * κ (polar r 0) * (f i 1)⁻¹ at e
            rw [eqact] at e
            simp only [mul_zero, add_zero] at e
            rw [e]
            fin_cases i <;> erw [Fin.sum_univ_one] <;>
              ext a b <;> change Fin 1 at a b <;> fin_cases a <;> fin_cases b <;>
              change _ = _ * (1 : ℝ) <;> exact (mul_one _).symm
        · rintro ⟨w, _, h⟩ ⟨t,s⟩ x
          change κ _ = f i s * κ x * (f i s)⁻¹
          rw [eqact]
          obtain ⟨r, hr, p, rfl⟩ := cover x
          rw [reflected, h r hr _, h r hr p]
          rfl
      · have empty : IsEmpty (Fin (o2BasisCard ⟨i,0,hi⟩ ⟨j,0,hj⟩)) := by
          simpa [o2BasisCard, eq] using (inferInstance : IsEmpty (Fin 0))
        letI := empty
        constructor
        · intro h
          refine ⟨fun b => isEmptyElim b, fun b => isEmptyElim b, ?_⟩
          intro r hr p
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          have a := h (0,-1) (polar r 0)
          rw [reflected] at a
          change κ _ = f i (-1) * κ (polar r 0) * (f j (-1))⁻¹ at a
          rw [show (f j (-1))⁻¹ = f j (-1) from scalar _ _] at a
          have b := h (p,1) (polar r 0)
          rw [reflected] at b
          change κ _ = f i 1 * κ (polar r 0) * (f j 1)⁻¹ at b
          rw [idact] at b
          simp only [mul_zero, add_zero] at a b
          rw [b]
          have e := congrArg (fun (A : Matrix (Fin 1) (Fin 1) ℝ) => A 0 0) a
          ext u v
          change Fin 1 at u v
          fin_cases u
          fin_cases v
          change κ (polar r 0) (0 : Fin 1) (0 : Fin 1) = 0
          fin_cases i <;> fin_cases j <;> first | exact (eq rfl).elim | (norm_num [f, Matrix.mul_apply, Matrix.vecMul, dotProduct] at e; linarith)
        · rintro ⟨w, _, h⟩ g x
          have hz (y : Plane) : κ y = 0 := by
            obtain ⟨r, hr, p, rfl⟩ := cover y
            have z := h r hr p
            simp only [Finset.univ_eq_empty, Finset.sum_empty] at z
            exact z
          rw [hz, hz x]
          erw [Matrix.mul_zero, Matrix.zero_mul] <;> rfl
    case succ.succ m n =>
      change Plane → Matrix (Fin 2) (Fin 2) ℝ at κ
      let M : ℝ := ((m+1 : ℕ) : ℝ)
      let N : ℝ := ((n+1 : ℕ) : ℝ)
      let V (a b x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
        !![a*Real.cos x + b*Real.cos y, -a*Real.sin x + b*Real.sin y;
           a*Real.sin x + b*Real.sin y, a*Real.cos x - b*Real.cos y]
      let c (A : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
        ![(A 0 0 + A 1 1)/2, (A 0 0 - A 1 1)/2]
      have seed (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A = flipMat (-1) * A * flipMat (-1)) :
          V (c A 0) (c A 1) 0 0 = A := by
        have h01 := congrArg (fun (B : Matrix (Fin 2) (Fin 2) ℝ) => B 0 1) h
        have h10 := congrArg (fun (B : Matrix (Fin 2) (Fin 2) ℝ) => B 1 0) h
        norm_num [flipMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h01 h10
        ext u v
        fin_cases u <;> fin_cases v <;> simp [V,c] <;> linarith
      have move (a b x y u v : ℝ) (s : ℤˣ) :
          (rotMat u * flipMat s) * V a b x y * (rotMat v * flipMat s)⁻¹ =
            V a b (((s : ℤ) : ℝ)*x+(u-v)) (((s : ℤ) : ℝ)*y+(u+v)) := by
        rw [Matrix.mul_inv_rev, invrot, invflip]
        rcases Int.units_eq_one_or s with rfl | rfl <;>
          ext i j <;> fin_cases i <;> fin_cases j <;>
          norm_num [rotMat, flipMat, V, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;> ring
      have expand (w : Fin 2 → ℝ) (p : ℝ) :
          (∑ b : Fin 2, w b • o2Basis ⟨i,m+1,hi⟩ ⟨j,n+1,hj⟩ b p) = V (w 0) (w 1) ((M-N)*p) ((M+N)*p) := by
        rw [Fin.sum_univ_two]
        ext u v
        change Fin 2 at u v
        fin_cases u <;> fin_cases v <;> change w 0 * _ + w 1 * _ = _
        all_goals norm_num [o2Basis, rotMat, flipMat, Matrix.mul_apply, Fin.sum_univ_two, M, N, V] <;> ring <;> simp
      constructor
      · intro h
        let w (b : Fin 2) (r : ℝ) := c (κ (polar r 0)) b
        have orbit (r p : ℝ) : κ (polar r p) = V (w 0 r) (w 1 r) ((M-N)*p) ((M+N)*p) := by
          have a := h (0,-1) (polar r 0)
          rw [reflected] at a
          change κ (polar r (0 + _*0)) = (rotMat (M*0) * flipMat (-1)) * κ (polar r 0) * (rotMat (N*0) * flipMat (-1))⁻¹ at a
          simp only [mul_zero, add_zero, rotzero, Matrix.one_mul, invflip] at a
          have e := h (p,1) (polar r 0)
          rw [reflected] at e
          change κ (polar r (p+_*0)) = (rotMat (M*p) * flipMat 1) * κ (polar r 0) * (rotMat (N*p) * flipMat 1)⁻¹ at e
          simp only [mul_zero, add_zero] at e
          rw [e]
          conv_lhs => arg 1; arg 2; rw [← seed _ a]
          rw [move]
          simp only [mul_zero, zero_add, sub_mul, add_mul]
          rfl
        refine ⟨w, ?_, ?_⟩
        · intro b hb
          have fixed (p : ℝ) : V (w 0 0) (w 1 0) 0 0 = V (w 0 0) (w 1 0) ((M-N)*p) ((M+N)*p) := by
            have e := (orbit 0 0).symm.trans ((show κ (polar 0 0) = κ (polar 0 p) by simp [polar]).trans (orbit 0 p))
            simpa only [mul_zero] using e
          change Fin 2 at b
          fin_cases b
          · have hn : M-N ≠ 0 := by
              intro hz
              have e := sub_eq_zero.mp hz
              dsimp only [M,N] at e
              have he : m+1 = n+1 := by exact_mod_cast e
              apply hb
              simp [o2BasisFreq, he]
            have hp : (M-N)*(Real.pi/(M-N)) = Real.pi := by field_simp
            have e := congrArg (fun A => c A 0) (fixed (Real.pi/(M-N)))
            simp [c,V,hp] at e
            change w 0 0 = 0
            linarith
          · have hn : M+N ≠ 0 := by dsimp [M,N]; positivity
            have hp : (M+N)*(Real.pi/(M+N)) = Real.pi := by field_simp
            have e := congrArg (fun A => c A 1) (fixed (Real.pi/(M+N)))
            simp [c,V,hp] at e
            change w 1 0 = 0
            linarith
        · intro r hr p
          erw [expand]
          exact orbit r p
      · rintro ⟨w, _, h⟩ ⟨t,s⟩ x
        obtain ⟨r, hr, p, rfl⟩ := cover x
        rw [reflected, h r hr _, h r hr _]
        erw [expand, expand]
        erw [move (w (0 : Fin 2) r) (w (1 : Fin 2) r) ((M-N)*p) ((M+N)*p) (M*t) (N*t) s]
        congr 1 <;> ring
    case zero.succ k =>
      change Plane → Matrix (Fin 1) (Fin 2) ℝ at κ
      let K : ℝ := ((k+1 : ℕ) : ℝ)
      let f (s : ℤˣ) : Matrix (Fin 1) (Fin 1) ℝ := !![((s : ℤ) : ℝ) ^ (i : ℕ)]
      let V (a t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
        a • !![Real.cos (t+((i : ℕ) : ℝ)*(Real.pi/2)), Real.sin (t+((i : ℕ) : ℝ)*(Real.pi/2))]
      let c (A : Matrix (Fin 1) (Fin 2) ℝ) := if i = 0 then A 0 0 else A 0 1
      have fi (s : ℤˣ) : (f s)⁻¹ = f s := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;> ext u v <;>
          fin_cases u <;> fin_cases v <;>
          norm_num [f, Matrix.inv_subsingleton, Matrix.diagonal_apply, Ring.inverse_eq_inv]
      have seed (A : Matrix (Fin 1) (Fin 2) ℝ) (h : A = f (-1) * A * (rotMat (0) * flipMat (-1))⁻¹) :
          V (c A) 0 = A := by
        rw [rotzero, Matrix.one_mul, invflip] at h
        have h0 := congrArg (fun (B : Matrix (Fin 1) (Fin 2) ℝ) => B 0 0) h
        have h1 := congrArg (fun (B : Matrix (Fin 1) (Fin 2) ℝ) => B 0 1) h
        fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;>
          norm_num [rotzero, invflip, fi, f, c, V, flipMat, Matrix.mul_apply,
            Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 ⊢ <;> linarith
      have move (a x u : ℝ) (s : ℤˣ) : f s * (V a x) * (rotMat (u) * flipMat s)⁻¹ = V a (((s : ℤ) : ℝ)*x+u) := by
        rw [Matrix.mul_inv_rev, invrot, invflip]
        rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i <;>
          ext l q <;> fin_cases l <;> fin_cases q <;>
          norm_num [f, V, rotMat, flipMat, Matrix.mul_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
      have expand (w : Fin 1 → ℝ) (p : ℝ) :
          (∑ b : Fin 1, w b • o2Basis ⟨i,0,hi⟩ ⟨j,k+1,hj⟩ b p) = V (w 0) (K*p) := by
        rw [Fin.sum_univ_one]
        rfl
      constructor
      · intro h
        let w (r : ℝ) := c (κ (polar r 0))
        have orbit (r p : ℝ) : κ (polar r p) = V (w r) (K*p) := by
          have a := h (0,-1) (polar r 0)
          rw [reflected] at a
          change κ (polar r (0+_*0)) = f (-1) * (κ (polar r 0)) * (rotMat (K*0) * flipMat (-1))⁻¹ at a
          simp only [mul_zero, add_zero] at a
          have e := h (p,1) (polar r 0)
          rw [reflected] at e
          change κ (polar r (p+_*0)) = f 1 * (κ (polar r 0)) * (rotMat (K*p) * flipMat 1)⁻¹ at e
          simp only [mul_zero, add_zero] at e
          rw [e]
          conv_lhs => arg 1; arg 2; rw [← seed _ a]
          rw [move]
          simp only [mul_zero, zero_add] <;> rfl
        refine ⟨fun _ r => w r, ?_, ?_⟩
        · intro b _
          have hk : K ≠ 0 := by dsimp [K]; positivity
          have hp : K*(Real.pi/K) = Real.pi := by field_simp
          have e := (orbit 0 0).symm.trans ((show κ (polar 0 0) = κ (polar 0 (Real.pi/K)) by simp [polar]).trans (orbit 0 (Real.pi/K)))
          rw [mul_zero, hp] at e
          have z := congrArg c e
          fin_cases i <;> norm_num [c,V,Real.cos_add,Real.sin_add] at z <;> linarith
        · intro r hr p
          erw [expand]
          exact orbit r p
      · rintro ⟨w, _, h⟩ ⟨t,s⟩ x
        obtain ⟨r, hr, p, rfl⟩ := cover x
        rw [reflected, h r hr _, h r hr _]
        erw [expand, expand]
        erw [move _ (K*p) (K*t) s]
        congr 1 <;> ring
    case succ.zero k =>
      change Plane → Matrix (Fin 2) (Fin 1) ℝ at κ
      let K : ℝ := ((k+1 : ℕ) : ℝ)
      let f (s : ℤˣ) : Matrix (Fin 1) (Fin 1) ℝ := !![((s : ℤ) : ℝ) ^ (j : ℕ)]
      let V (a t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
        a • !![Real.cos (t+((j : ℕ) : ℝ)*(Real.pi/2)); Real.sin (t+((j : ℕ) : ℝ)*(Real.pi/2))]
      let c (A : Matrix (Fin 2) (Fin 1) ℝ) := if j = 0 then A 0 0 else A 1 0
      have fi (s : ℤˣ) : (f s)⁻¹ = f s := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases j <;> ext u v <;>
          fin_cases u <;> fin_cases v <;>
          norm_num [f, Matrix.inv_subsingleton, Matrix.diagonal_apply, Ring.inverse_eq_inv]
      have seed (A : Matrix (Fin 2) (Fin 1) ℝ) (h : A = (rotMat (0) * flipMat (-1)) * A * (f (-1))⁻¹) :
          V (c A) 0 = A := by
        have h0 := congrArg (fun (B : Matrix (Fin 2) (Fin 1) ℝ) => B 0 0) h
        have h1 := congrArg (fun (B : Matrix (Fin 2) (Fin 1) ℝ) => B 1 0) h
        fin_cases j <;> ext u v <;> fin_cases u <;> fin_cases v <;>
          norm_num [rotzero, invflip, fi, f, c, V, flipMat, Matrix.mul_apply,
            Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 ⊢ <;> linarith
      have move (a x u : ℝ) (s : ℤˣ) : (rotMat (u) * flipMat s) * (V a x) * (f s)⁻¹ = V a (((s : ℤ) : ℝ)*x+u) := by
        rw [fi]
        rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases j <;>
          ext l q <;> fin_cases l <;> fin_cases q <;>
          norm_num [f, V, rotMat, flipMat, Matrix.mul_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
      have expand (w : Fin 1 → ℝ) (p : ℝ) :
          (∑ b : Fin 1, w b • o2Basis ⟨i,k+1,hi⟩ ⟨j,0,hj⟩ b p) = V (w 0) (K*p) := by
        rw [Fin.sum_univ_one]
        rfl
      constructor
      · intro h
        let w (r : ℝ) := c (κ (polar r 0))
        have orbit (r p : ℝ) : κ (polar r p) = V (w r) (K*p) := by
          have a := h (0,-1) (polar r 0)
          rw [reflected] at a
          change κ (polar r (0+_*0)) = (rotMat (K*0) * flipMat (-1)) * (κ (polar r 0)) * (f (-1))⁻¹ at a
          simp only [mul_zero, add_zero] at a
          have e := h (p,1) (polar r 0)
          rw [reflected] at e
          change κ (polar r (p+_*0)) = (rotMat (K*p) * flipMat 1) * (κ (polar r 0)) * (f 1)⁻¹ at e
          simp only [mul_zero, add_zero] at e
          rw [e]
          conv_lhs => arg 1; arg 2; rw [← seed _ a]
          rw [move]
          simp only [mul_zero, zero_add] <;> rfl
        refine ⟨fun _ r => w r, ?_, ?_⟩
        · intro b _
          have hk : K ≠ 0 := by dsimp [K]; positivity
          have hp : K*(Real.pi/K) = Real.pi := by field_simp
          have e := (orbit 0 0).symm.trans ((show κ (polar 0 0) = κ (polar 0 (Real.pi/K)) by simp [polar]).trans (orbit 0 (Real.pi/K)))
          rw [mul_zero, hp] at e
          have z := congrArg c e
          fin_cases j <;> norm_num [c,V,Real.cos_add,Real.sin_add] at z <;> linarith
        · intro r hr p
          erw [expand]
          exact orbit r p
      · rintro ⟨w, _, h⟩ ⟨t,s⟩ x
        obtain ⟨r, hr, p, rfl⟩ := cover x
        rw [reflected, h r hr _, h r hr _]
        erw [expand, expand]
        erw [move _ (K*p) (K*t) s]
        congr 1 <;> ring

end SteerableE2CNN
