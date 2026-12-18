-- Prove2me | solution 1 for Han2026Stern.thm_second
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:04:25.900068+00:00
-- url     : https://prove2.me/submissions/2aae1d8d-49c0-4536-96ef-b9c2ee5f0c43

import Theorems.hex_c9.hex_91.Thm_Han2026Stern_sternLike_rec

open Han2026Stern Polynomial Finset Matrix

noncomputable section
namespace SternLikeGap

private abbrev R := ZMod 4
local instance : Nontrivial R := ⟨0, 1, by decide⟩
private abbrev g := sternLike
private def z : ℕ → ℤ
  | 0 => 0
  | n+1 => g n

private theorem g0 : g 0 = 1 := sternLike_rec.1
private theorem ge (n : ℕ) : g (2*n) = g n - z n := by
  cases n with
  | zero => simp [z]
  | succ n =>
    unfold g
    rw [sternLike_rec.2 _ (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega),
      show 2*(n+1)/2 = n+1 by omega, show (2*(n+1)-2)/2=n by omega]
    simp [z, g]

private theorem go (n : ℕ) : g (2*n+1) = -2*z n := by
  unfold g
  rw [sternLike_rec.2 _ (by omega), if_neg (by omega), if_neg (by omega)]
  cases n with
  | zero => simp [z]
  | succ n => rw [if_pos (by omega), show (2*(n+1)+1-3)/2=n by omega]; simp [z, g]

private theorem g1 : g 1 = 0 := by simpa [z] using go 0
private theorem g2 : g 2 = -1 := by simpa [g1,g0,z] using ge 1

private theorem gp (n : ℕ) : g n % 2 = 1 - n%2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · cases k with
      | zero => simp [hk, g0]
      | succ k =>
        have h1 := ih k (by omega)
        have h2 := ih (k+1) (by omega)
        rw [show n = 2*(k+1) by omega, ge, z]
        omega
    · rw [hk, go]; omega

private theorem zp (n : ℕ) : z n % 2 = n%2 := by
  cases n with
  | zero => simp [z]
  | succ n => rw [z, gp]; omega

private def δ (n : ℕ) := (g (n+2)-g n)/2
private def b (n : ℕ) := (g (n+2)-2*g (n+1)+g n)/2
private def h (n : ℕ) := δ (n+2) - δ n
private def D (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
  h (i.val+j.val) - 2*δ i.val*δ j.val + 2*δ (i.val+1)*δ (j.val+1)

private theorem delta (n : ℕ) : 2*δ n = g (n+2) - g n := by
  unfold δ; have := gp (n+2); have := gp n; omega

private theorem diff (n : ℕ) : 2*b n = g (n+2) - 2*g (n+1) + g n := by
  unfold b; have := gp (n+2); have := gp n; omega

private theorem de (n : ℕ) : δ (2*n+2) = b n := by
  have hh := delta (2*n+2)
  rw [show 2*n+2+2=2*(n+2) by omega, show 2*n+2=2*(n+1) by omega, ge, ge, z, z] at hh
  have ht := diff n
  rw [show 2*n+2=2*(n+1) by omega]; omega

private theorem dodd (n : ℕ) : δ (2*n+1) = -g (2*n) := by
  have hh := delta (2*n+1)
  rw [show 2*n+1+2=2*(n+1)+1 by omega, go, go, z] at hh
  rw [ge]; omega

private theorem be (n : ℕ) : b (2*n+2) = b n + g (n+1) + g n := by
  have ht := diff (2*n+2)
  rw [show 2*n+2+2=2*(n+2) by omega, show 2*n+2=2*(n+1) by omega, ge, go, ge, z, z] at ht
  have := diff n
  rw [show 2*n+2=2*(n+1) by omega]; omega

private theorem bo (n : ℕ) : b (2*n+1) = -g (n+1) - z n := by
  have ht := diff (2*n+1)
  rw [show 2*n+1+2=2*(n+1)+1 by omega, show 2*n+1+1=2*(n+1) by omega, go, go, ge, z] at ht
  omega

private theorem bop (n : ℕ) : b (2*n+1) % 2 = 0 := by
  rw [bo]; have := gp (n+1); have := zp n; omega

private theorem b0 : b 0 = 0 := by unfold b; norm_num [g0,g1,g2]
private theorem h0 : h 0 = 1 := by
  have h1 := delta 0; rw [g0, g2] at h1
  have h2 : δ 2 = 0 := (de 0).trans b0
  rw [h,h2]; omega

private theorem ho (n : ℕ) : h (2*n+1) % 2 = 0 := by
  unfold h
  rw [show 2*n+1+2=2*(n+1)+1 by omega, dodd, dodd]
  have := gp (2*(n+1)); have := gp (2*n); omega

private theorem he (n : ℕ) : h (2*n+2) = b (n+1)-b n := by
  unfold h
  rw [show 2*n+2+2=2*(n+1)+2 by omega, de, de]

private def tr (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℤ := Matrix.of fun i j =>
  (if j=i then 1 else 0) + (if 2 ≤ i.val then
    -(if j.val+2=i.val then 1 else 0) - (if j.val=0 then 2*δ (i.val-2) else 0) +
      (if j.val=1 then 2*δ (i.val-1) else 0) else 0)

private theorem tr_det (n : ℕ) : (tr n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply prod_eq_one
    intro i _
    simp only [tr, Matrix.of_apply, if_true]
    split_ifs <;> omega
  · intro i j hij
    have hlt : i.val < j.val := hij
    simp only [tr, Matrix.of_apply]
    split_ifs <;> omega

private theorem tr0 (n : ℕ) (v : Fin (n+2) → ℤ) : tr n 0 ⬝ᵥ v = v 0 := by
  simp [dotProduct, tr]

private theorem tr1 (n : ℕ) (v : Fin (n+2) → ℤ) : tr n (Fin.succ 0) ⬝ᵥ v = v (Fin.succ 0) := by
  simp [dotProduct, tr]

private theorem tr2 (n : ℕ) (i : Fin n) (v : Fin (n+2) → ℤ) :
    tr n i.succ.succ ⬝ᵥ v = v i.succ.succ - v i.castSucc.castSucc -
      2*δ i.val*v 0 + 2*δ (i.val+1)*v (Fin.succ 0) := by
  have he (j : Fin (n+2)) : j.val+2=i.val+1+1 ↔ j=i.castSucc.castSucc := by
    rw [Fin.ext_iff]; simp
  have ho (j : Fin (n+2)) : j.val=1 ↔ j=(0 : Fin (n+1)).succ := by rw [Fin.ext_iff]; simp
  simp only [dotProduct, tr, Matrix.of_apply, he, ho, Fin.val_eq_zero_iff, Fin.val_succ,
    show 2 ≤ i.val+1+1 by omega, if_true, show i.val+1+1-2 = i.val by omega,
    Nat.add_sub_cancel, add_mul, sub_mul, neg_mul, ite_mul, one_mul, zero_mul,
    sum_add_distrib, sum_sub_distrib, sum_neg_distrib, sum_ite_eq', mem_univ]
  ring

private theorem reduction (n : ℕ) : hankel g (n+2) = -(2^n*(D n).det) := by
  let A := Matrix.of fun i j : Fin (n+2) => g (i.val+j.val)
  let B := tr n * A
  let H := B * (tr n).transpose
  have eb (i j : Fin (n+2)) : B i j = tr n i ⬝ᵥ (fun k => g (k.val+j.val)) := rfl
  have eh (i j : Fin (n+2)) : H i j = tr n j ⬝ᵥ B i := by
    simp only [H, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mul_comm]
  have b0' (i : Fin (n+2)) : B i 0 = if i = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [eb,tr0]; simp [g0]
    · rw [eb,tr1]; simp [g1]
    · rw [eb,tr2]; simp [g0,g1,delta]
  have b1' (i : Fin (n+2)) : B i (Fin.succ 0) = if i = Fin.succ 0 then -1 else 0 := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [eb,tr0]; simp [g1]
    · rw [eb,tr1]; norm_num [g2]
    · rw [eb,tr2,if_neg (show k.succ.succ ≠ Fin.succ 0 by simp only [ne_eq, Fin.succ_inj, Fin.succ_ne_zero, not_false_eq_true])]
      simp [g1,g2,delta]
  have ht : hankel g (n+2) = H.det := by
    simp only [H,B,Matrix.det_mul,Matrix.det_transpose,tr_det,one_mul,mul_one]; rfl
  have h0' (i : Fin (n+2)) : H i 0 = if i=0 then 1 else 0 := by rw [eh,tr0,b0']
  have h1' (i : Fin (n+1)) : H i.succ (Fin.succ 0) = if i=0 then -1 else 0 := by
    rw [eh,tr1,b1']; simp only [Fin.succ_inj]
  have tail : (H.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ = (2 : ℤ) • D n := by
    ext i j
    simp only [Matrix.submatrix_apply, eh, tr2, b0', b1', Fin.succ_ne_zero,
      Fin.succ_inj, if_false, mul_zero, sub_zero, add_zero, eb, Matrix.smul_apply,
      D, Matrix.of_apply, smul_eq_mul, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, zero_add]
    unfold h
    have h1 := delta (i.val+j.val+2)
    have h2 := delta (i.val+j.val)
    have h3 := delta j.val
    have h4 := delta (j.val+1)
    simp only [← Nat.add_assoc, Nat.add_right_comm _ 1 j.val, Nat.add_right_comm _ 1 (j.val+1), zero_add]
    linear_combination -h1 + h2 + 2*δ i.val*h3 - 2*δ (i.val+1)*h4
  rw [ht, Matrix.det_succ_column_zero]
  simp only [h0', mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    if_true, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero]
  simp only [Matrix.submatrix_apply, h1', mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true, Fin.val_zero, pow_zero, one_mul, neg_one_mul, Fin.succAbove_zero,
    tail, Matrix.det_smul, Fintype.card_fin]

private def a (i : ℕ) := b (i+1) - b i
private def a₁ (i : ℕ) := a (2*i)
private def a₂ (i : ℕ) := a (4*i)

private theorem a₁p (i : ℕ) : a₁ i % 2 = b (2*i) % 2 := by
  have := bop i; unfold a₁ a; omega

private theorem a₁s (i : ℕ) : a₁ (i+1) % 4 = (b i - g i + g (i+1)) % 4 := by
  unfold a₁ a
  rw [show 2*(i+1)=2*i+2 by omega, be, show 2*i+2+1=2*(i+1)+1 by omega, bo, z]
  rw [show i+1+1=i+2 by omega]
  have := diff i; omega

private theorem a₂s (i : ℕ) : a₂ (i+1) % 4 = (-g (2*i))%4 := by
  have ht : a₂ (i+1) = a₁ (2*i+1+1) := by unfold a₂ a₁; congr 1; omega
  have hu := a₁s (2*i+1)
  rw [bo, show 2*i+1+1=2*(i+1) by omega, go, ge, z] at hu
  rw [ht,show 2*i+1+1=2*(i+1) by omega,ge]; omega

private theorem a₂e (i : ℕ) : a₂ (2*i+2) % 4 = (g i + z i)%4 := by
  have ht := a₂s (2*i+1)
  rw [ge,go,show z (2*i+1)=g (2*i) from rfl, ge] at ht
  rw [show 2*i+2=2*i+1+1 by omega,ht]; congr 1; ring

private theorem a₂p (i : ℕ) : a₂ (i+1) % 2 = 1 := by
  have := a₂s i; have := gp (2*i); omega

private theorem a₂z (i : ℕ) : (z (2*i) + 2*z i)%4 = (2*a₂ i)%4 := by
  cases i with
  | zero => norm_num [z, a₂,a, b0, show b 1 = 0 by simpa [g1,z] using bo 0]
  | succ i =>
    rw [show 2*(i+1)=2*i+1+1 by omega, z,z,go]
    have := a₂p i; have := gp i; have := zp i; omega

private theorem a₂eq (i : ℕ) : a₂ (4*i) % 4 = a₂ (2*i) % 4 := by
  cases i with
  | zero => rfl
  | succ i =>
    have ht := a₂e (2*i+1)
    rw [go, show z (2*i+1) = g (2*i) from rfl, ge] at ht
    rw [show 4*(i+1)=2*(2*i+1)+2 by omega, show 2*(i+1)=2*i+2 by omega, ht, a₂e]
    omega

private theorem ta (i : ℕ) :
    (a (2*i+2)+2*a (2*i+3)+a (2*i+4))%4 = (a i-2*b (i+1))%4 := by
  unfold a
  rw [be, show 2*i+4+1=2*(i+2)+1 by omega, bo, z,
    show 2*i+4=2*(i+1)+2 by omega, be, show 2*i+3=2*(i+1)+1 by omega, bo, z]
  congr 1
  linear_combination diff (i+1)

private theorem tb (i : ℕ) :
    (a₁ (2*i+2)+2*a₁ (2*i+3)+a₁ (2*i+4))%4 = (-g (i+1)+z i+2*b i)%4 := by
  have e1 : a₁ (2*i+2) = a₂ (i+1) := by unfold a₁ a₂; congr 1; omega
  have e2 : a₁ (2*i+4) = a₂ (i+2) := by unfold a₁ a₂; congr 1; omega
  have h1 := a₂s i
  have h2 := a₂s (i+1)
  rw [ge] at h1
  rw [ge,z,show i+1+1=i+2 by omega] at h2
  have h3 := a₁p (2*i+3)
  rw [show 2*(2*i+3)=2*(2*i+2)+2 by omega, be, be] at h3
  have := gp i; have := gp (i+1); have := gp (2*i+2); have := gp (2*i+2+1)
  rw [e1,e2]; omega

private theorem tc (i : ℕ) :
    (a₂ (2*i+2)+2*a₂ (2*i+3)+a₂ (2*i+4))%4 = (g i + z i + 2 + g (i+1) + g i)%4 := by
  have h1 := a₂e i
  have h2 := a₂e (i+1)
  rw [z] at h2
  have ht := a₂p (2*i+2)
  rw [show 2*i+2+1=2*i+3 by omega] at ht
  rw [show 2*i+4=2*(i+1)+2 by omega]; omega

private def A (i : ℕ) : R := a i
private def B (i : ℕ) : R := a₁ i
private def Cc (i : ℕ) : R := a₂ i
private def J (i : ℕ) : R := 1 + (b i : R)
private def K (_ : ℕ) : R := 1
private def H (i : ℕ) : R := h i
private def U (i : ℕ) : R := δ i

private theorem cast2 (x y : ℤ) (h : x%2=y%2) : 2*(x:R)=2*(y:R) := by
  have he : (↑(2*x) : R) = ↑(2*y) := (ZMod.intCast_eq_intCast_iff' _ _ 4).mpr (by omega)
  push_cast at he; exact he

private theorem cast4 (x y : ℤ) (h : x%4=y%4) : (x:R)=(y:R) :=
  (ZMod.intCast_eq_intCast_iff' _ _ 4).mpr h

private theorem pa (i : ℕ) : 2*(A (2*i+2)+2*A (2*i+3)+A (2*i+4)) = 2*(A i) := by
  have hh := cast2 (a (2*i+2)+2*a (2*i+3)+a (2*i+4)) (a i) (by
    have := ta i; omega)
  try push_cast at hh
  exact hh

private theorem paa (i : ℕ) : A (2*(2*i)+2)+2*A (2*(2*i)+3)+A (2*(2*i)+4) = A (2*i) := by
  have hh := cast4 (a (2*(2*i)+2)+2*a (2*(2*i)+3)+a (2*(2*i)+4)) (a (2*i)) (by
    have := ta (2*i); have := bop i; omega)
  try push_cast at hh
  exact hh

private theorem pb (i : ℕ) : 2*(B (2*i+2)+2*B (2*i+3)+B (2*i+4)) = 2*(0) := by
  have hh := cast2 (a₁ (2*i+2)+2*a₁ (2*i+3)+a₁ (2*i+4)) (0) (by
    have := tb i; have := gp (i+1); have := zp i; omega)
  try push_cast at hh
  exact hh

private theorem pbb (i : ℕ) : B (2*(2*i)+2)+2*B (2*(2*i)+3)+B (2*(2*i)+4) = 2*B i+2*Cc i := by
  have hh := cast4 (a₁ (2*(2*i)+2)+2*a₁ (2*(2*i)+3)+a₁ (2*(2*i)+4)) (2*a₁ i+2*a₂ i) (by
    have hh := tb (2*i); rw [go] at hh; have := a₂z i; have := a₁p i; omega)
  try push_cast at hh
  exact hh

private theorem pc (i : ℕ) : 2*(Cc (2*i+2)+2*Cc (2*i+3)+Cc (2*i+4)) = 2*(0) := by
  have hh := cast2 (a₂ (2*i+2)+2*a₂ (2*i+3)+a₂ (2*i+4)) (0) (by
    have := tc i; have := gp (i+1); have := zp i; omega)
  try push_cast at hh
  exact hh

private theorem pcc (i : ℕ) : Cc (2*(2*i)+2)+2*Cc (2*(2*i)+3)+Cc (2*(2*i)+4) = 2*Cc i := by
  have hh := cast4 (a₂ (2*(2*i)+2)+2*a₂ (2*(2*i)+3)+a₂ (2*(2*i)+4)) (2*a₂ i) (by
    have hh := tc (2*i); rw [go] at hh; have := gp (2*i); have := a₂z i; omega)
  try push_cast at hh
  exact hh

private theorem rb (i : ℕ) : 2*(B (2*i+1)+B (2*i+2)) = 2*(B i) := by
  have hh := cast2 (a₁ (2*i+1)+a₁ (2*i+2)) (a₁ i) (by
    have := a₁s (2*i); have hh := a₂s i; have ht : a₁ (2*i+2) = a₂ (i+1) := by unfold a₁ a₂; congr 1; omega
    have := a₁p i; have := gp (2*i+1); omega)
  try push_cast at hh
  exact hh

private theorem rc (i : ℕ) : 2*(Cc (2*i+1)+Cc (2*i+2)) = 2*(0) := by
  have hh := cast2 (a₂ (2*i+1)+a₂ (2*i+2)) (0) (by
    have := a₂p (2*i); have h := a₂p (2*i+1); rw [show 2*i+1+1=2*i+2 by omega] at h; omega)
  try push_cast at hh
  exact hh

private theorem ec (i : ℕ) : 2*(Cc (2*i)) = 2*(Cc i) := by
  have hh := cast2 (a₂ (2*i)) (a₂ i) (by
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 2*(i+1)=2*i+1+1 by omega]
      exact (a₂p (2*i+1)).trans (a₂p i).symm)
  try push_cast at hh
  exact hh

private theorem ecc (i : ℕ) : Cc (2*(2*i)) = Cc (2*i) := by
  have hh := cast4 (a₂ (2*(2*i))) (a₂ (2*i)) (by
    have := a₂eq i; rw [show 2*(2*i) = 4*i by omega]; omega)
  try push_cast at hh
  exact hh

private theorem ao (i : ℕ) : 2*(A (2*i+1)) = 2*(1+b i) := by
  have hh := cast2 (a (2*i+1)) (1+b i) (by
    unfold a; rw [show 2*i+1+1=2*i+2 by omega, be]; have := bop i; have := gp i; have := gp (i+1); omega)
  try push_cast at hh
  exact hh

private theorem ae (i : ℕ) : 2*(A (2*i+2)) = 2*(1+b i) := by
  have hh := cast2 (a (2*i+2)) (1+b i) (by
    unfold a; rw [be,show 2*i+2+1=2*(i+1)+1 by omega]
    have := bop (i+1); have := gp i; have := gp (i+1); omega)
  try push_cast at hh
  exact hh

private theorem aj (i : ℕ) : 2*((1+b i)+(1+b (i+1))) = 2*(A i) := by
  have hh := cast2 ((1+b i)+(1+b (i+1))) (a i) (by
    unfold a; omega)
  try push_cast at hh
  exact hh

private theorem je (i : ℕ) : 2*(1+b (2*i)) = 2*(1+B i) := by
  have hh := cast2 (1+b (2*i)) (1+a₁ i) (by
    have := a₁p i; omega)
  try push_cast at hh
  exact hh

private theorem jr (i : ℕ) : 2*(J (2*i+1)+J (2*i+2)) = 2*J i := by
  have hh := cast2 ((1+b (2*i+1))+(1+b (2*i+2))) (1+b i) (by
    rw [be]; have := bop i; have := gp i; have := gp (i+1); omega)
  try push_cast at hh
  exact hh

private theorem hzero (i : ℕ) : 2*(H (2*(2*i))) = 2*(B i+1+Cc i) := by
  have hh := cast2 (h (2*(2*i))) (a₁ i+1+a₂ i) (by
    cases i with
    | zero => norm_num [h0,a₁,a₂,a,b0,show b 1 = 0 by simpa [g1,z] using bo 0]
    | succ i =>
      rw [show 2*(2*(i+1))=2*(2*i+1)+2 by omega, he]
      rw [show 2*i+1+1=2*(i+1) by omega]
      have := a₁p (i+1); have := a₂p i; have := bop i; omega)
  try push_cast at hh
  exact hh

private theorem hone (i : ℕ) : 2*(H (2*(2*i+1))) = 2*(B i) := by
  have hh := cast2 (h (2*(2*i+1))) (a₁ i) (by
    rw [show 2*(2*i+1)=2*(2*i)+2 by omega, he]; have := bop i; have := a₁p i; omega)
  try push_cast at hh
  exact hh

private theorem htwo (i : ℕ) : 2*(H (2*(2*i+2))) = 2*(1+b i) := by
  have hh := cast2 (h (2*(2*i+2))) (1+b i) (by
    rw [show 2*(2*i+2)=2*(2*i+1)+2 by omega, he, show 2*i+1+1=2*i+2 by omega, be]; have := bop i; have := gp i; have := gp (i+1); omega)
  try push_cast at hh
  exact hh

private theorem hodd (i : ℕ) : 2*(H (2*i+1)) = 2*(0) := by
  have hh := cast2 (h (2*i+1)) (0) (by
    have := ho i; omega)
  try push_cast at hh
  exact hh

private theorem uodd (i : ℕ) : 2*(U (2*i+1)) = 2*(1) := by
  have hh := cast2 (δ (2*i+1)) (1) (by
    rw [dodd]; have := gp (2*i); omega)
  try push_cast at hh
  exact hh

private def M (f : ℕ → R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun i => LinearMap.mul R R (f i)

private theorem mono (f : ℕ → R) (i : ℕ) (r : R) : M f (monomial i r) = f i * r := by
  simp [M, Polynomial.lsum_apply, sum_monomial_index]

private theorem me (f : ℕ → R) (q : R[X]) (d : ℕ) :
    M f (X ^ d * expand R 2 q) = M (fun i => f (2*i+d)) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, map_add]
  | monomial n c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
      C_mul_X_pow_eq_monomial, mono, mono, mul_comm n, add_comm d]

private theorem mx (f : ℕ → R) (q : R[X]) (d : ℕ) :
    M f (X ^ d * q) = M (fun i => f (i+d)) q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
      C_mul_X_pow_eq_monomial, mono, C_mul_X_pow_eq_monomial, mono, add_comm d]

private theorem mf_add (f g : ℕ → R) (q : R[X]) :
    M (fun i => f i + g i) q = M f q + M g q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]; ring
  | monomial n c => rw [mono, mono, mono, add_mul]

private theorem mf_two (f : ℕ → R) (q : R[X]) :
    M (fun i => 2 * f i) q = 2 * M f q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial n c => rw [mono, mono, mul_assoc]

private theorem mf_zero (q : R[X]) : M (fun _ => 0) q = 0 := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | monomial n c => rw [mono, zero_mul]

private def p : R[X] := X ^ 1 + X ^ 2
private abbrev e := expand R 2
private def r (f : ℕ → R) (n : ℕ) := f (2*n+1) + f (2*n+2)
private def t (f : ℕ → R) (n : ℕ) := f (2*n+2) + 2*f (2*n+3) + f (2*n+4)
private def L (j : ℕ) (x : R[X]) := 2 * M (fun i => A (i+j)) x
private def H₀ (i : ℕ) := H (2*i)

private theorem em (f : ℕ → R) (x : R[X]) : M f (e x) = M (fun i => f (2*i)) x := by
  simpa using me f x 0

private theorem pm (f : ℕ → R) (x : R[X]) : M f (p * e x) = M (r f) x := by
  unfold r
  simp only [p,e,add_mul,map_add,me,mf_add]

private theorem qm (f : ℕ → R) (x : R[X]) : M f (p ^ 2 * e x) = M (t f) x := by
  have h : p ^ 2 = X ^ 2 + (X ^ 3 + X ^ 3) + X ^ 4 := by unfold p; ring
  unfold t
  simp only [h,e,add_mul,map_add,me,mf_add,two_mul]

private theorem mt {f g : ℕ → R} (h : ∀ i, 2*f i=2*g i) (x : R[X]) :
    2*M f x = 2*M g x := by rw [← mf_two, ← mf_two, funext h]

private theorem sqeq {f g u : ℕ → R} (h : ∀ i, 2*f i=2*g i)
    (h' : ∀ i, f (2*i) = g (2*i)+2*u i) (x : R[X]) :
    M f (x^2) = M g (x^2)+2*M u x := by
  induction x using Polynomial.induction_on' with
  | add x y hx hy =>
    rw [show (x+y)^2 = x^2+y^2+(x*y+x*y) by ring]
    simp only [map_add]
    have := mt h (x*y)
    grind only
  | monomial n c =>
    rw [sq, monomial_mul_monomial, mono, mono, mono, ← two_mul, h']
    have h := (show ∀ a b : R, 2*(a*(b*b)) = 2*(a*b) by decide) (u n) c
    grind only

private theorem qa (x : R[X]) : M A ((p * e x)^2) = M A (x^2) := by
  rw [mul_pow, ← map_pow, qm]
  have hx := sqeq (f := t A) (g := A) (u := fun _ => 0) pa
    (fun i => by rw [mul_zero, add_zero]; exact paa i) x
  simpa only [mf_zero,mul_zero,add_zero] using hx

private theorem qb (x : R[X]) : M B ((p * e x)^2) = 2*M B x + 2*M Cc x := by
  rw [mul_pow, ← map_pow, qm]
  have hx := sqeq (f := t B) (g := fun _ => 0) (u := fun i => B i + Cc i) pb
    (fun i => by rw [zero_add, mul_add]; exact pbb i) x
  simpa only [mf_zero,zero_add,mf_add,mul_add] using hx

private theorem qc (x : R[X]) : M Cc ((p * e x)^2) = 2*M Cc x := by
  rw [mul_pow, ← map_pow, qm]
  have hx := sqeq (f := t Cc) (g := fun _ => 0) (u := Cc) pc
    (fun i => by rw [zero_add]; exact pcc i) x
  simpa only [mf_zero,zero_add] using hx

private theorem qce (x : R[X]) : M Cc ((e x)^2) = M Cc (x^2) := by
  rw [← map_pow, em]
  have hx := sqeq (f := fun i => Cc (2*i)) (g := Cc) (u := fun _ => 0) ec
    (fun i => by rw [mul_zero,add_zero]; exact ecc i) x
  simpa only [mf_zero, mul_zero, add_zero] using hx

private theorem eb (x : R[X]) : M B (e x) = M Cc x := by
  rw [em]
  have h : (fun i => B (2*i)) = Cc := by funext i; unfold B Cc a₁ a₂; rw [← mul_assoc]; rfl
  rw [h]

private theorem ea (x : R[X]) : M A (e x) = M B x := em A x

private theorem meC (x : R[X]) : 2*M Cc (e x) = 2*M Cc x := by rw [em]; exact mt ec x
private theorem mpC (x : R[X]) : 2*M Cc (p*e x) = 0 := by
  rw [pm, mt (g := fun _ => 0) (f := r Cc) rc, mf_zero, mul_zero]
private theorem mpB (x : R[X]) : 2*M B (p*e x) = 2*M B x := by rw [pm]; exact mt rb x

private def Quad (x : R[X]) : Prop := M A (x^2) = 0 ∧ M B (x^2) = 0 ∧ M Cc (x^2) = 0 ∧
    2*M B x = 0 ∧ 2*M Cc x = 0
private def Cross (x y : R[X]) : Prop := 2*M B (x*y) = 0 ∧ 2*M Cc (x*y) = 0

private theorem qe {x y : R[X]} (hx : Quad x) (hy : Quad y) (h : Cross x y) : Quad (e (x+y)) := by
  unfold Quad Cross at *
  rw [qce, ← map_pow, ea, eb, eb, meC, show (x+y)^2 = x^2+y^2+(x*y+x*y) by ring]
  simp only [map_add]
  grind only

private theorem qp {x : R[X]} (hx : Quad x) : Quad (p*e x) := by
  unfold Quad at *
  rw [qa, qb, qc, mpB, mpC]
  grind only

private theorem cross_step {x y : R[X]} (hx : Quad x) (hy : Quad y) (h : Cross x y) :
    Cross (e (x+y)) (p*e y) ∧ Cross (p*e x) (e (x+y)) := by
  unfold Cross Quad at *
  rw [show e (x+y)*(p*e y) = p*e ((x+y)*y) by rw [map_mul]; ring,
      show p*e x*e (x+y) = p*e (x*(x+y)) by rw [map_mul]; ring,
      mpB, mpC, mpB, mpC, add_mul, mul_add, ← sq, ← sq, map_add, map_add]
  grind only

private theorem le1 (j : ℕ) (x : R[X]) :
    L (2*j+1) (e x) = 2*M (fun i => J (i+j)) x := by
  rw [L, em]
  apply mt; intro i
  rw [← add_assoc, ← mul_add]; exact ao (i+j)

private theorem le2 (j : ℕ) (x : R[X]) :
    L (2*j+2) (e x) = 2*M (fun i => J (i+j)) x := by
  rw [L, em]
  apply mt; intro i
  rw [← add_assoc, ← mul_add]; exact ae (i+j)

private theorem les (j : ℕ) (x : R[X]) :
    L (2*j+1) (e x) + L (2*(j+1)+1) (e x) = L j x := by
  rw [le1,le1,← mul_add,← mf_add]
  apply mt; intro i
  rw [← add_assoc]; exact aj (i+j)

private theorem lp (j : ℕ) (x : R[X]) : L j (p * e x) = L (j+1) (e x) + L (j+2) (e x) := by
  simp only [L,p,add_mul,map_add,mx,mul_add,Nat.add_assoc]
  rw [Nat.add_comm 1 j, Nat.add_comm 2 j]

private theorem lp0 (j : ℕ) (x : R[X]) : L (2*j) (p*e x) = 0 := by
  rw [lp,le1,le2]; grind only

private theorem lp1 (j : ℕ) (x : R[X]) : L (2*j+1) (p*e x) = L j x := by
  rw [lp,show 2*j+1+2 = 2*(j+1)+1 by omega, le2, ← le1, les]

private theorem jp (x : R[X]) : 2*M J (p*e x) = 2*M J x := by rw [pm]; exact mt jr x
private theorem jexp (x : R[X]) : 2*M J (e x) = 2*M K x + 2*M B x := by
  rw [em, mt (g := fun i => K i+B i) (f := fun i => J (2*i)) je, mf_add, mul_add]
private theorem kp (x : R[X]) : 2*M K (p*e x) = 0 := by
  rw [pm, mt (g := fun _ => 0) (f := r K) (by intro i; unfold r K; decide), mf_zero,mul_zero]
private theorem ke (x : R[X]) : M K (e x) = M K x := em K x
private theorem hp0 (x : R[X]) : 2*M H₀ (p*e x) = 2*M B x + 2*M J x := by
  rw [pm, mt (g := fun i => B i+J i) (f := r H₀) (by
    intro i; rw [r,mul_add,mul_add]; exact congrArg₂ (·+·) (hone i) (htwo i)), mf_add,mul_add]
private theorem he0 (x : R[X]) : 2*M H₀ (e x) = 2*M B x+2*M K x+2*M Cc x := by
  rw [em, mt (g := fun i => B i+K i+Cc i) (f := fun i => H₀ (2*i)) hzero,
    mf_add,mf_add,mul_add,mul_add]

private def GoodL (n : ℕ) (x : R[X]) : Prop := 2*M J x = 2 ∧ 2*M H₀ x = 2 ∧
    L (2*n+1) x = 2 ∧ ∀ j, j ≤ 2*n → L j x = 0

private theorem goodp {n : ℕ} {x : R[X]} (hx : Quad x) (h : GoodL n x) :
    GoodL (2*n+1) (p*e x) := by
  refine ⟨(jp x).trans h.1, by rw [hp0,hx.2.2.2.1,h.1,zero_add], ?_, ?_⟩
  · rw [lp1]; exact h.2.2.1
  intro j hj
  rcases Nat.even_or_odd j with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show j=2*k by omega, lp0]
  · rw [hk,lp1,h.2.2.2 _ (by omega)]

private theorem goode {n : ℕ} {x y : R[X]} (hx : Quad x) (hy : Quad y)
    (hk : 2*M K x + 2*M K y = 2) (h : GoodL n x) (h' : 0 < n → GoodL (n-1) y)
    (h0 : n = 0 → y = 0) : GoodL (2*n) (e (x+y)) := by
  have hx0 := hx.2.2.2.1; have hx1 := hx.2.2.2.2
  have hy0 := hy.2.2.2.1; have hy1 := hy.2.2.2.2
  refine ⟨by rw [jexp,map_add,map_add]; grind only,
    by rw [he0,map_add,map_add,map_add]; grind only, ?_⟩
  by_cases hn : n=0
  · rw [h0 hn, add_zero, hn]
    refine ⟨?_,?_⟩
    · rw [le1]; exact h.1
    intro j hj
    have : j=0 := by omega
    rw [this,L]; simp only [Nat.add_zero]; rw [ea]; exact hx0
  specialize h' (by omega)
  have addL (j : ℕ) : L j (x+y) = L j x + L j y := by simp [L,mul_add]
  have hodd (k : ℕ) (hkl : k < 2*n) : L (2*k+1) (e (x+y)) = 0 := by
    induction k with
    | zero => rw [le1]; simp only [Nat.add_zero,map_add,mul_add,h.1,h'.1]; decide
    | succ k ih =>
      have ht := les k (x+y)
      rw [ih (by omega),addL,h.2.2.2 _ (by omega),h'.2.2.2 _ (by omega),zero_add,add_zero] at ht
      exact ht
  constructor
  · have ht := les (2*n-1) (x+y)
    rw [hodd _ (by omega), zero_add, addL, h.2.2.2 _ (by omega), zero_add,
      show 2*n-1=2*(n-1)+1 by omega, h'.2.2.1] at ht
    rw [show 2*(n-1)+1+1 = 2*n by omega] at ht
    exact ht
  intro j hj
  rcases Nat.even_or_odd j with ⟨k,hk'⟩ | ⟨k,hk'⟩
  · cases k with
    | zero =>
      rw [show j=0 by omega, L]; simp only [Nat.add_zero]; rw [ea,map_add,mul_add,hx0,hy0,zero_add]
    | succ k => rw [show j=2*k+2 by omega, le2, ← le1, hodd _ (by omega)]
  · rw [hk',hodd _ (by omega)]

private def Good (n : ℕ) (x y : R[X]) : Prop :=
  x.Monic ∧ x.natDegree = 2*n ∧ (y=0 ∨ y.natDegree+2 ≤ 2*n) ∧
  Quad x ∧ Quad y ∧ Cross x y ∧ 2*M K x + 2*M K y = 2 ∧
  GoodL n x ∧ (0 < n → GoodL (n-1) y) ∧ (n = 0 → y=0)

private theorem base : Good 0 1 0 := by
  have h1 (f : ℕ → R) : M f 1 = f 0 := by simpa using mono f 0 1
  have hb1 : b 1 = 0 := by simpa [z,g1] using bo 0
  have hb2 : b 2 = 1 := by simpa [b0,g0,g1] using be 0
  simp [Good,Quad,Cross,GoodL,L,h1,A,B,Cc,H₀,J,K,H,a,a₁,a₂,h0,b0,hb1,hb2]

private theorem deg_p : p.Monic ∧ p.natDegree = 2 := by
  have hd : (X^1 : R[X]).degree < (X^2 : R[X]).degree := by rw [degree_X_pow,degree_X_pow]; norm_num
  exact ⟨(monic_X_pow _).add_of_right hd, by rw [p,natDegree_add_eq_right_of_degree_lt hd,natDegree_X_pow]⟩

private theorem next {n : ℕ} {x y : R[X]} (h : Good n x y) :
    (0 < n → Good (2*n) (e (x+y)) (p*e y)) ∧ Good (2*n+1) (p*e x) (e (x+y)) := by
  obtain ⟨hm,hd,hy,hx,hy',hc,hk,hl,hl',h0⟩ := h
  have hsum := goode hx hy' hk hl hl' h0
  have hdxy : (x+y).Monic ∧ (x+y).natDegree = 2*n := by
    rcases hy with rfl | hy
    · simpa using And.intro hm hd
    have ht : y.degree < x.degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show y.natDegree < 2*n by omega))
    exact ⟨hm.add_of_left ht, (natDegree_add_eq_left_of_degree_lt ht).trans hd⟩
  have hde : (e (x+y)).natDegree = 4*n := by rw [natDegree_expand, hdxy.2]; ring
  have hpx : (p*e x).natDegree = 4*n+2 := by
    rw [deg_p.1.natDegree_mul (hm.expand (by decide)), deg_p.2, natDegree_expand, hd]; ring
  constructor
  · intro hn
    refine ⟨hdxy.1.expand (by decide), by rw [hde]; ring, Or.inr ?_, qe hx hy' hc, qp hy',
      (cross_step hx hy' hc).1, by rw [ke,map_add,mul_add,kp,add_zero,hk], hsum,fun _ => ?_,by omega⟩
    · apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
      rw [deg_p.2,natDegree_expand]
      rcases hy with rfl | hy
      · simp; omega
      omega
    · rw [show 2*n-1=2*(n-1)+1 by omega]; exact goodp hy' (hl' hn)
  · refine ⟨deg_p.1.mul (hm.expand (by decide)), by rw [hpx]; ring, Or.inr (by omega),
      qp hx, qe hx hy' hc, (cross_step hx hy' hc).2,
      by rw [ke,map_add,mul_add,kp,zero_add,hk],goodp hx hl,fun _ => ?_,by omega⟩
    simpa using hsum

private theorem good_exists (n : ℕ) : ∃ x y, Good n x y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨1, 0, hn.symm ▸ base⟩
    obtain ⟨x,y,h⟩ := ih (n/2) (by omega)
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show n/2 = k by omega] at h
      rw [show n = 2*k by omega]
      exact ⟨_, _, (next h).1 (by omega)⟩
    · rw [show n/2 = k by omega] at h
      rw [hk]
      exact ⟨_, _, (next h).2⟩

private theorem moment_fin {n : ℕ} (f : ℕ → R) (x : R[X]) (hd : x.natDegree < n) :
    M f x = ∑ i : Fin n, f i.val * x.coeff i.val := by
  conv_lhs => rw [x.as_sum_range' n hd, map_sum]
  simp only [mono]
  exact (Fin.sum_univ_eq_sum_range (fun i => f i * x.coeff i) n).symm

private theorem moment_sq {n : ℕ} (x : R[X]) (hd : x.natDegree < n) :
    M H (x^2) = ∑ i : Fin n, x.coeff i.val * ∑ j : Fin n, H (i.val+j.val) * x.coeff j.val := by
  have h : x = ∑ i : Fin n, monomial i.val (x.coeff i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (x.coeff i))]
    exact x.as_sum_range' _ hd
  conv_lhs => rw [sq, h]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, monomial_mul_monomial, mono]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def moment (q : R[X]) (i : ℕ) := 2*M (fun k => H (k+i)) q

private theorem odd_moment (x : R[X]) (j : ℕ) : moment (e x) (2*j+1) = 0 := by
  rw [moment,em,mt (g := fun _ => 0) (f := fun i => H (2*i+(2*j+1))) (by
    intro i; rw [← add_assoc, ← mul_add]; exact hodd (i+j)),mf_zero,mul_zero]

private theorem even_moment (x : R[X]) (j : ℕ) : moment (e x) (2*j+2) = L j x := by
  rw [moment,em]
  have hh : (fun i => H (2*i+(2*j+2))) = (fun i => A (i+j)) := by
    funext i; rw [← add_assoc, ← mul_add, H, he]; rfl
  rw [hh]; rfl

private theorem shifted (q : R[X]) (k j : ℕ) : moment (X^k*q) j = moment q (j+k) := by
  rw [moment,moment,mx]
  simp only [Nat.add_assoc,Nat.add_comm k j]

private theorem cert (n : ℕ) : ∃ x : R[X], x.Monic ∧ x.natDegree = 2*n ∧
    Quad x ∧ 2*M J x = 2 ∧ moment (e x) 0 = 2 ∧ moment (e x) (4*n+4) = 2 ∧
    ∀ i, 0 < i → i < 4*n+4 → moment (e x) i = 0 := by
  obtain ⟨x,y,hm,hd,_,hq,_,_,_,hx,_⟩ := good_exists n
  refine ⟨x,hm,hd,hq,hx.1,?_,?_,?_⟩
  · rw [moment,em]; simp only [Nat.add_zero]; exact hx.2.1
  · rw [show 4*n+4=2*(2*n+1)+2 by omega,even_moment]; exact hx.2.2.1
  · intro i hi hi'
    rcases Nat.even_or_odd i with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show i=2*(k-1)+2 by omega,even_moment,hx.2.2.2 _ (by omega)]
    · rw [hk,odd_moment]

private def row (n d : ℕ) (v : ℕ → R) (i : ℕ) :=
  ∑ j ∈ range n, 2 * H (i+j+d) * v j
private def Clean (n d : ℕ) : Prop :=
  ∀ v : ℕ → R, (∀ i, i < n → row n d v i = 0) → ∀ j, j < n → 2*v j=0

private theorem test {n d a : ℕ} {v : ℕ → R} {q : R[X]} (hd : q.natDegree < n)
    (hv : ∀ i, i < n → q.coeff i ≠ 0 → row n d v i = 0)
    (ha : a < n) (h1 : moment q (a+d) = 2) (h0 : ∀ j, j < a → moment q (j+d) = 0)
    (ht : ∀ j, a < j → j < n → 2*v j = 0 ∨ moment q (j+d) = 0) : 2*v a = 0 := by
  have hr : (∑ j ∈ range n, moment q (j+d) * v j) = 0 := by
    have h (j : ℕ) : moment q (j+d) * v j = ∑ i ∈ range n, q.coeff i * (2 * H (i+j+d)*v j) := by
      rw [moment,moment_fin _ q hd,Fin.sum_univ_eq_sum_range
        (fun i => H (i+(j+d))*q.coeff i), mul_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [add_assoc i j d]; ring
    simp_rw [h]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [← mul_sum]
    by_cases hz : q.coeff i = 0
    · rw [hz,zero_mul]
    exact mul_eq_zero_of_right _ (hv i (mem_range.mp hi) hz)
  rw [sum_eq_single a _ (by simp [ha]),h1] at hr
  · exact hr
  intro j hj hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [h0 j h,zero_mul]
  · rcases ht j h (mem_range.mp hj) with hn|hn
    · rw [moment,mul_right_comm,hn,zero_mul]
    rw [hn,zero_mul]

private theorem cut {n d m : ℕ} {v : ℕ → R} (hm : m ≤ n)
    (h : ∀ j, m ≤ j → j < n → 2*v j = 0) (i : ℕ) : row m d v i = row n d v i := by
  apply sum_subset (range_mono hm)
  intro j hj hn
  rw [mul_right_comm, h j (by simpa using hn) (mem_range.mp hj), zero_mul]

private theorem clean_shift (k : ℕ) : Clean (4*k) 1 := by
  induction k with
  | zero => intro v _ j hj; omega
  | succ k ih =>
    obtain ⟨x,_,hd,_,_,_,hu,hz⟩ := cert k
    intro v hv
    have ht (r : ℕ) (hr : r < 4) : 2*v (4*k+3-r) = 0 := by
      induction r using Nat.strong_induction_on with
      | h r ih' =>
        apply test (q := X^r*e x) (d := 1) (n := 4*(k+1)) _ (fun i hi _ => hv i hi) (by omega)
        · rw [shifted,show 4*k+3-r+1+r=4*k+4 by omega,hu]
        · intro j hj; rw [shifted,hz _ (by omega) (by omega)]
        · intro j hj hj'
          left; simpa only [show 4*k+3-(4*k+3-j) = j by omega] using ih' (4*k+3-j) (by omega) (by omega)
        · apply lt_of_le_of_lt natDegree_mul_le
          rw [natDegree_X_pow, natDegree_expand,hd]; omega
    have he (j : ℕ) (hj : 4*k ≤ j) (hj' : j < 4*(k+1)) : 2*v j = 0 := by
      simpa only [show 4*k+3-(4*k+3-j)=j by omega] using ht (4*k+3-j) (by omega)
    intro j hj
    by_cases h : j < 4*k
    · exact ih v (fun i hi => (cut (by omega) he i).trans (hv i (by omega))) j h
    exact he j (by omega) hj

private theorem clean_one (k : ℕ) : Clean (4*k+1) 0 := by
  obtain ⟨x,_,hd,_,_,h0,_,hz⟩ := cert k
  intro v hv
  have hv0 : 2*v 0 = 0 := by
    refine test (q := e x) (n := 4*k+1) (d := 0) ?_ (fun i hi _ => hv i hi) (by omega) h0
      (by intro j hj; omega) (fun j hj hj' => Or.inr (hz j hj (by omega)))
    rw [natDegree_expand, hd]; omega
  have ht (i : ℕ) (hi : i < 4*k) : row (4*k) 1 (fun j => v (j+1)) i = 0 := by
    have h := hv i (by omega)
    unfold row at *
    rw [sum_range_succ',mul_right_comm (2 : R) _ (v 0),hv0,zero_mul,add_zero] at h
    simpa only [Nat.add_zero,Nat.add_assoc] using h
  intro j hj
  cases j with
  | zero => exact hv0
  | succ j => exact clean_shift k _ ht j (by omega)

private theorem clean_four (k : ℕ) : Clean (4*k+4) 0 := by
  obtain ⟨x,_,hd,_,_,_,hu,hz⟩ := cert k
  intro v hv
  have hlast : 2*v (4*k+3) = 0 := by
    apply test (q := X^1*e x) (d := 0) (n := 4*k+4) _ (fun i hi _ => hv i hi) (by omega)
    · rw [shifted,add_zero,hu]
    · intro j hj; rw [shifted,hz _ (by omega) (by omega)]
    · intro j hj hj'; omega
    · apply lt_of_le_of_lt natDegree_mul_le; rw [natDegree_X_pow,natDegree_expand,hd]; omega
  have hmid : 2*v (4*k+2) = 0 := by
    apply test (q := X^2*e x) (d := 0) (n := 4*k+4) _ (fun i hi _ => hv i hi) (by omega)
    · rw [shifted,add_zero,hu]
    · intro j hj; rw [shifted,hz _ (by omega) (by omega)]
    · intro j hj hj'; left; rw [show j=4*k+3 by omega,hlast]
    · apply lt_of_le_of_lt natDegree_mul_le; rw [natDegree_X_pow,natDegree_expand,hd]; omega
  have hfirst : 2*v (4*k+1) = 0 := by
    apply test (q := X^3*e x) (d := 0) (n := 4*k+4) _ (fun i hi _ => hv i hi) (by omega)
    · rw [shifted,add_zero,hu]
    · intro j hj; rw [shifted,hz _ (by omega) (by omega)]
    · intro j hj hj'; left; rcases show j=4*k+2 ∨ j=4*k+3 by omega with rfl|rfl <;> assumption
    · apply lt_of_le_of_lt natDegree_mul_le; rw [natDegree_X_pow,natDegree_expand,hd]; omega
  have he (j : ℕ) (hj : 4*k+1 ≤ j) (hj' : j < 4*k+4) : 2*v j = 0 := by
    rcases show j=4*k+1 ∨ j=4*k+2 ∨ j=4*k+3 by omega with rfl|rfl|rfl <;> assumption
  intro j hj
  by_cases ht : j < 4*k+1
  · exact clean_one k v (fun i hi => (cut (by omega) he i).trans (hv i (by omega))) j ht
  exact he j (by omega) hj

private theorem clean_gap (k n : ℕ) (hl : 4*k+2 ≤ n) (hu : n ≤ 4*k+3)
    (v : ℕ → R) (hv : ∀ i, i < n → i ≠ 4*k+1 → row n 0 v i = 0)
    (hz : 2*v (4*k+1) = 0) : ∀ j, j < n → 2*v j=0 := by
  obtain ⟨x,_,hd,_,_,_,hx,ho⟩ := cert k
  have he (j : ℕ) (hj : 4*k+1 ≤ j) (hj' : j < n) : 2*v j = 0 := by
    by_cases hj0 : j=4*k+1
    · rw [hj0,hz]
    rw [show j=4*k+2 by omega]
    apply test (q := X^2*e x) (d := 0) (n := n)
    · apply lt_of_le_of_lt natDegree_mul_le; rw [natDegree_X_pow,natDegree_expand,hd]; omega
    · intro i hi hne; apply hv i hi; rintro rfl
      apply hne
      rw [coeff_X_pow_mul']
      split_ifs with hh
      · rw [coeff_expand (by decide : 0 < 2), if_neg (by omega)]
      rfl
    · omega
    · rw [shifted,add_zero,hx]
    · intro i hi; rw [shifted,ho _ (by omega) (by omega)]
    · intro i hi hi'; omega
  intro j hj
  by_cases ht : j < 4*k+1
  · exact clean_one k v (fun i hi => (cut (by omega) he i).trans (hv i (by omega) (by omega))) j ht
  exact he j (by omega) hj

private def matrix (n : ℕ) := (D n).map (Int.cast : ℤ → R)

private theorem entry (n : ℕ) (i j : Fin n) : matrix n i j = H (i.val+j.val) -
    2*U i.val*U j.val + 2*U (i.val+1)*U (j.val+1) := by
  simp [matrix,D,H,U]

private theorem symm (n : ℕ) : (matrix n).transpose = matrix n := by
  ext i j; rw [Matrix.transpose_apply, entry,entry, Nat.add_comm i.val j.val]; ring

private theorem twice (n : ℕ) (i j : Fin n) : 2*matrix n i j = 2*H (i.val+j.val) := by
  rw [entry]; grind only

private theorem odd_det {n : ℕ} (P : Matrix (Fin n) (Fin n) R)
    (hk : ∀ v : Fin n → R, (∀ i, 2*(P *ᵥ v) i = 0) → ∀ j, 2*v j=0) : 2*P.det = 2 := by
  let f : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
  have hf : ∀ x : R, f x = 0 ↔ 2*x=0 := by decide
  have hu : ∀ x : R, f x ≠ 0 → 2*x=2 := by decide
  apply hu
  rw [RingHom.map_det]
  intro hd
  obtain ⟨w,hw,hwk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let v := fun i => ((w i).val : R)
  have hl (i : Fin n) : f (v i) = w i := by simp [v]
  have hh (i : Fin n) : 2*(P *ᵥ v) i = 0 := by
    rw [← hf]
    simp only [mulVec,dotProduct,map_sum,map_mul,hl]
    exact congrFun hwk i
  apply hw; funext j
  rw [← hl]; exact (hf _).mpr (hk v hh j)

private def extend {n : ℕ} (v : Fin n → R) (i : ℕ) := if h : i < n then v ⟨i,h⟩ else 0

private theorem row_eq {n : ℕ} (v : Fin n → R) (i : Fin n) :
    row n 0 (extend v) i.val = 2*(matrix n *ᵥ v) i := by
  unfold row
  rw [← Fin.sum_univ_eq_sum_range (fun j => 2 * H (i.val+j+0) * extend v j),
      mulVec,dotProduct,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [extend, dif_pos j.isLt, add_zero, ← mul_assoc, twice]

private theorem unit_of_clean {n : ℕ} (h : Clean n 0) : 2*(matrix n).det = 2 := by
  apply odd_det
  intro v hv j
  have hu (i : ℕ) (hi : i < n) : row n 0 (extend v) i = 0 :=
    (row_eq v ⟨i,hi⟩).trans (hv ⟨i,hi⟩)
  simpa [extend] using h (extend v) hu j.val j.isLt

private theorem gap_det {n k : ℕ} (hl : 4*k+2 ≤ n) (hu : n ≤ 4*k+3)
    (l : Fin n) (hl' : l.val = 4*k+1) (v : Fin n → R) (hv : v l = 1)
    (hk : ∀ i, 2*(matrix n *ᵥ v) i = 0) (hq : v ⬝ᵥ (matrix n *ᵥ v) = 2) :
    (matrix n).det = 2 := by
  let P := matrix n
  have unique (w : Fin n → R) (hw : ∀ i, i ≠ l → 2*(P *ᵥ w) i=0) (hw0 : 2*w l = 0) :
      ∀ j, 2*w j=0 := by
    have hr (i : ℕ) (hi : i<n) (hne : i ≠ 4*k+1) : row n 0 (extend w) i = 0 :=
      (row_eq w ⟨i,hi⟩).trans (hw ⟨i,hi⟩ (by intro e; exact hne ((congrArg Fin.val e).trans hl')))
    have hz : 2*extend w (4*k+1) = 0 := by rw [← hl',extend,dif_pos l.isLt]; exact hw0
    intro j
    simpa [extend] using clean_gap k n hl hu (extend w) hr hz j.val j.isLt
  let u : Fin n → R := fun i => P.adjugate l i
  have hd : 2*u l = 2 := by
    rw [show u l = P.adjugate l l from rfl,Matrix.adjugate_apply]
    apply odd_det
    intro w hw
    simp only [Matrix.updateRow_mulVec,single_dotProduct,one_mul] at hw
    exact unique w (fun i hi => by simpa [hi] using hw i) (by simpa using hw l)
  have hc (i : Fin n) (hne : i ≠ l) : (P *ᵥ u) i=0 := by
    have h := congrArg (fun T : Matrix (Fin n) (Fin n) R => T l i) (Matrix.adjugate_mul P)
    simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,if_neg (Ne.symm hne),smul_zero] at h
    rw [← show P.transpose = P from symm n,Matrix.mulVec,dotProduct]
    simp only [Matrix.transpose_apply,u]
    simpa only [mul_comm] using h
  have he : ∀ i, 2*(u-v) i=0 := by
    apply unique
    · intro i hi; rw [Matrix.mulVec_sub,Pi.sub_apply,hc _ hi,mul_sub,mul_zero,hk,sub_zero]
    · rw [Pi.sub_apply,mul_sub,hd,hv,mul_one,sub_self]
  have ht : u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (show ∀ x y z : R, 2*(x-y)=0 → 2*z=0 → x*z=y*z by decide) _ _ _ (he i) (hk i)
  change (P.adjugate *ᵥ (P *ᵥ v)) l = _ at ht
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, hv, mul_one] at ht
  exact ht.trans hq

private theorem quadratic {n : ℕ} {x : R[X]} (hd : x.natDegree < n) :
    let v := fun i : Fin n => x.coeff i.val
    v ⬝ᵥ (matrix n *ᵥ v) = M H (x^2) - 2*(M U x)^2 + 2*(M (fun i => U (i+1)) x)^2 := by
  dsimp only
  rw [moment_sq x hd, moment_fin U x hd, moment_fin _ x hd, sq, sq]
  simp only [Matrix.mulVec,dotProduct,entry,Finset.sum_mul,Finset.mul_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

private theorem gap {n k : ℕ} (hl : 4*k+2 ≤ n) (hu : n ≤ 4*k+3) : (matrix n).det = 2 := by
  obtain ⟨x,hm,hd,hq,hj,_,_,ho⟩ := cert k
  let q := X^1 * e x
  have hdm : q.Monic := (monic_X_pow _).mul (hm.expand (by decide))
  have hdq : q.natDegree = 4*k+1 := by
    rw [show q = _ from rfl,(monic_X_pow _).natDegree_mul (hm.expand (by decide)),
        natDegree_X_pow,natDegree_expand,hd]; ring
  have hlt : q.natDegree < n := by omega
  let l : Fin n := ⟨4*k+1,by omega⟩
  let v := fun i : Fin n => q.coeff i.val
  apply gap_det hl hu l rfl v
  · change q.coeff (4*k+1)=1
    rw [← hdq]; exact hdm
  · intro i
    have ht : moment q i.val = 0 := by
      rw [show q = _ from rfl,shifted,ho _ (by omega) (by omega)]
    rw [moment, moment_fin _ _ hlt, mul_sum] at ht
    rw [mulVec,dotProduct,mul_sum]
    refine Eq.trans ?_ ht
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc,twice,Nat.add_comm i.val j.val,mul_assoc]
  · have ha : M H (q^2) = 0 := by
      rw [show q^2=X^2 * e (x^2) by dsimp [q]; rw [map_pow]; ring, me]
      have heq : (fun i => H (2*i+2)) = A := by funext i; rw [H,he]; rfl
      rw [heq]; exact hq.1
    have h1 : 2*M U q = 2*M K x := by
      rw [show q=_ from rfl,me]; exact mt uodd x
    have h2 : M (fun i => U (i+1)) q = M (fun i => (b i:R)) x := by
      rw [show q=_ from rfl,me]
      have ht : (fun i => U (2*i+1+1)) = (fun i => (b i:R)) := by
        funext i; rw [U,de]
      rw [ht]
    have h3 : 2*(M K x+M (fun i => (b i:R)) x)=2 := by
      rw [← mf_add]; exact hj
    rw [quadratic hlt,ha,h2]
    exact (show ∀ a b c : R, 2*a=2*b → 2*(b+c)=2 → 0-2*a^2+2*c^2=2 by decide) _ _ _ h1 h3

private theorem val_D (m : ℕ) : (D m).det ≠ 0 ∧
    padicValInt 2 (D m).det = if m%4=0 ∨ m%4=1 then 0 else 1 := by
  have hc : ((D m).det : R) = (matrix m).det := Int.cast_det _
  split_ifs with hm
  · have ho : 2*(matrix m).det=2 := by
      rcases hm with hm|hm
      · by_cases hz : m=0
        · subst m; simp
        obtain ⟨k,rfl⟩ : ∃ k, m=4*k+4 := ⟨m/4-1,by omega⟩
        exact unit_of_clean (clean_four k)
      obtain ⟨k,rfl⟩ : ∃ k, m=4*k+1 := ⟨m/4,by omega⟩
      exact unit_of_clean (clean_one k)
    have h : 2*(D m).det ≡ 2 [ZMOD 4] :=
      (ZMod.intCast_eq_intCast_iff _ _ 4).mp (by rw [Int.cast_mul,Int.cast_ofNat,hc,ho])
    rw [Int.ModEq] at h
    exact ⟨by omega, padicValInt.eq_zero_of_not_dvd (by omega)⟩
  · have ht := gap (k := m/4) (n := m) (by omega) (by omega)
    have h : (D m).det ≡ 2 [ZMOD 4] :=
      (ZMod.intCast_eq_intCast_iff _ _ 4).mp (by rw [Int.cast_ofNat,hc,ht])
    rw [Int.ModEq] at h
    obtain ⟨a,ha⟩ : (2 : ℤ) ∣ (D m).det := by omega
    have hodd : ¬ ((2 : ℕ) : ℤ) ∣ a := by omega
    refine ⟨by omega, ?_⟩
    rw [ha, padicValInt.mul (by decide) (by omega), padicValInt.eq_zero_of_not_dvd hodd,add_zero]
    exact padicValInt.self (by decide)

end SternLikeGap
end

open SternLikeGap

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    hankel sternLike n ≠ 0 ∧
      (2 ≤ n → padicValInt 2 (hankel sternLike n) =
        if n % 4 = 2 ∨ n % 4 = 3 then n - 2 else n - 1) := by
  by_cases h : n=1
  · subst n
    simp [hankel,Matrix.det_unique,sternLike_rec.1]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [reduction]
  obtain ⟨hd,hv⟩ := val_D m
  have hp : (2:ℤ)^m ≠ 0 := by positivity
  refine ⟨neg_ne_zero.mpr (mul_ne_zero hp hd), fun _ => ?_⟩
  have hneg (x : ℤ) : padicValInt 2 (-x) = padicValInt 2 x := by simp [padicValInt]
  have hpv : padicValInt 2 ((2:ℤ)^m) = m := by simp [padicValInt]
  rw [hneg,padicValInt.mul hp hd,hpv,hv]
  split_ifs <;> omega
