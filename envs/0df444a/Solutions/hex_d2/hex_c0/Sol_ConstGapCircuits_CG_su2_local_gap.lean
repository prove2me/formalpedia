-- Prove2me | solution 1 for ConstGapCircuits.CG.su2_local_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:45:03.978911+00:00
-- url     : https://prove2.me/submissions/57ad2290-1be7-4691-9fdf-cdc03e810e19

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks

open Matrix Complex
open scoped ComplexOrder

namespace SU2B

variable {d : ℕ}

abbrev Mt (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Vc (d : ℕ) := Fin d → ℂ

lemma mat_ext {P Q : Mt d} (h : ∀ v : Vc d, P *ᵥ v = Q *ᵥ v) : P = Q := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

lemma ip_adj (M : Mt d) (x y : Vc d) : star x ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, dotProduct_mulVec, conjTranspose_conjTranspose]

lemma ip_herm {M : Mt d} (hM : M.IsHermitian) (x y : Vc d) :
    star x ⬝ᵥ (M *ᵥ y) = star (M *ᵥ x) ⬝ᵥ y := by
  rw [ip_adj, hM.eq]

lemma ip_smul_left (c : ℂ) (x y : Vc d) : star (c • x) ⬝ᵥ y = star c * (star x ⬝ᵥ y) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

lemma ip_smul_right (c : ℂ) (x y : Vc d) : star x ⬝ᵥ (c • y) = c * (star x ⬝ᵥ y) := by
  rw [dotProduct_smul, smul_eq_mul]

lemma ip_self_re (x : Vc d) : ((star x ⬝ᵥ x).re : ℂ) = star x ⬝ᵥ x := by
  have h := dotProduct_star_self_nonneg x
  exact Complex.ext (by simp) (by simp [← (Complex.nonneg_iff.mp h).2])

lemma ip_self_nonneg (x : Vc d) : 0 ≤ (star x ⬝ᵥ x).re :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1

lemma ip_self_eq_zero {x : Vc d} : (star x ⬝ᵥ x).re = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply dotProduct_star_self_eq_zero.mp
    rw [← ip_self_re, h]; simp
  · rintro rfl; simp

lemma ip_self_pos {x : Vc d} (hx : x ≠ 0) : 0 < (star x ⬝ᵥ x).re :=
  lt_of_le_of_ne (ip_self_nonneg x) (fun h => hx (ip_self_eq_zero.mp h.symm))

lemma ip_eig_orth {M : Mt d} (hM : M.IsHermitian) {x y : Vc d} {a b : ℝ}
    (hx : M *ᵥ x = (a : ℂ) • x) (hy : M *ᵥ y = (b : ℂ) • y) (hab : a ≠ b) :
    star x ⬝ᵥ y = 0 := by
  have h1 := ip_herm hM x y
  rw [hx, hy, ip_smul_left, ip_smul_right] at h1
  have : ((b : ℂ) - (a : ℂ)) * (star x ⬝ᵥ y) = 0 := by
    have hs : star (a : ℂ) = a := Complex.conj_ofReal a
    rw [hs] at h1; rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (by exact_mod_cast (sub_eq_zero.mp h).symm) hab
  · exact h

structure IsProj (E X : Mt d) : Prop where
  idem : E * E = E
  herm : E.IsHermitian
  fix : ∀ v, E *ᵥ v = v ↔ X *ᵥ v = 0

namespace IsProj

variable {E X : Mt d} (h : IsProj E X)
include h

lemma mul_self_vec (v : Vc d) : E *ᵥ (E *ᵥ v) = E *ᵥ v := by
  rw [mulVec_mulVec, h.idem]

lemma X_E (v : Vc d) : X *ᵥ (E *ᵥ v) = 0 := (h.fix _).mp (h.mul_self_vec v)

lemma E_of_ker {v : Vc d} (hv : X *ᵥ v = 0) : E *ᵥ v = v := (h.fix v).mpr hv

lemma ip_E (x y : Vc d) : star x ⬝ᵥ (E *ᵥ y) = star (E *ᵥ x) ⬝ᵥ y := ip_herm h.herm x y

lemma XE_mat : X * E = 0 := mat_ext (fun v => by rw [← mulVec_mulVec, h.X_E]; simp)

lemma comm {T : Mt d} (hT : T.IsHermitian) (hTX : T * X = X * T) : T * E = E * T := by
  have key : ∀ S : Mt d, S * X = X * S → E * S * E = S * E := by
    intro S hS
    apply mat_ext; intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    apply h.E_of_ker
    rw [mulVec_mulVec, ← hS, ← mulVec_mulVec, h.X_E, mulVec_zero]
  have h1 := key T hTX
  have h2 := congrArg conjTranspose h1
  simp only [conjTranspose_mul, h.herm.eq, hT.eq] at h2
  rw [← h1, mul_assoc, h2]

end IsProj

lemma proj_unique {P Q X : Mt d} (hP : IsProj P X) (hQ : IsProj Q X) : P = Q := by
  have h1 : Q * P = P := mat_ext (fun v => by
    rw [← mulVec_mulVec]; exact hQ.E_of_ker (hP.X_E v))
  have h2 : P * Q = Q := mat_ext (fun v => by
    rw [← mulVec_mulVec]; exact hP.E_of_ker (hQ.X_E v))
  have h3 := congrArg conjTranspose h1
  simp only [conjTranspose_mul, hP.herm.eq, hQ.herm.eq] at h3
  rw [← h3, h2]

structure SU2 (d : ℕ) where
  A : Mt d
  B : Mt d
  C : Mt d
  hA : A.IsHermitian
  hB : B.IsHermitian
  hC : C.IsHermitian
  hAB : A * B - B * A = (2 * Complex.I) • C
  hBC : B * C - C * B = (2 * Complex.I) • A
  hCA : C * A - A * C = (2 * Complex.I) • B

namespace SU2

variable (S : SU2 d)

def Lp : Mt d := S.A + Complex.I • S.B
def Lm : Mt d := S.A - Complex.I • S.B
def Cas : Mt d := S.A * S.A + S.B * S.B + S.C * S.C

lemma I2 : Complex.I * (2 * Complex.I) = -2 := by
  rw [mul_left_comm, Complex.I_mul_I]; ring

lemma C_Lp : S.C * S.Lp = S.Lp * S.C + (2 : ℂ) • S.Lp := by
  have e : S.C * S.Lp - S.Lp * S.C = (S.C * S.A - S.A * S.C) - Complex.I • (S.B * S.C - S.C * S.B) := by
    simp only [Lp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
  rw [S.hCA, S.hBC, smul_smul, I2] at e
  rw [← sub_eq_iff_eq_add', e, Lp]; module

lemma C_Lm : S.C * S.Lm = S.Lm * S.C - (2 : ℂ) • S.Lm := by
  have e : S.C * S.Lm - S.Lm * S.C = (S.C * S.A - S.A * S.C) + Complex.I • (S.B * S.C - S.C * S.B) := by
    simp only [Lm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; module
  rw [S.hCA, S.hBC, smul_smul, I2] at e
  have h0 : S.C * S.Lm = (S.C * S.Lm - S.Lm * S.C) + S.Lm * S.C := by abel
  rw [h0, e, Lm]; module

lemma Lm_Lp : S.Lm * S.Lp = S.Cas - S.C * S.C - (2 : ℂ) • S.C := by
  have e : S.Lm * S.Lp = S.A * S.A + S.B * S.B + Complex.I • (S.A * S.B - S.B * S.A) := by
    simp only [Lm, Lp, mul_add, sub_mul, mul_smul_comm, smul_mul_assoc]
    match_scalars <;> ring_nf <;> simp [Complex.I_sq]
  rw [e, S.hAB, smul_smul, I2, Cas]; module

lemma Lp_Lm : S.Lp * S.Lm = S.Cas - S.C * S.C + (2 : ℂ) • S.C := by
  have e : S.Lp * S.Lm = S.A * S.A + S.B * S.B - Complex.I • (S.A * S.B - S.B * S.A) := by
    simp only [Lm, Lp, add_mul, mul_sub, mul_smul_comm, smul_mul_assoc]
    match_scalars <;> ring_nf <;> simp [Complex.I_sq]
  rw [e, S.hAB, smul_smul, I2, Cas]; module

lemma Cas_comm_C : S.Cas * S.C = S.C * S.Cas := by
  have e : S.Cas * S.C - S.C * S.Cas = S.A * (S.A * S.C - S.C * S.A) + (S.A * S.C - S.C * S.A) * S.A
      + S.B * (S.B * S.C - S.C * S.B) + (S.B * S.C - S.C * S.B) * S.B := by
    simp only [Cas]; noncomm_ring
  have hAC : S.A * S.C - S.C * S.A = -((2 * Complex.I) • S.B) := by rw [← S.hCA]; abel
  rw [hAC, S.hBC] at e
  simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc] at e
  exact sub_eq_zero.mp (by rw [e]; module)

lemma Cas_comm_A : S.Cas * S.A = S.A * S.Cas := by
  have e : S.Cas * S.A - S.A * S.Cas = S.B * (S.B * S.A - S.A * S.B) + (S.B * S.A - S.A * S.B) * S.B
      + S.C * (S.C * S.A - S.A * S.C) + (S.C * S.A - S.A * S.C) * S.C := by
    simp only [Cas]; noncomm_ring
  have hBA : S.B * S.A - S.A * S.B = -((2 * Complex.I) • S.C) := by rw [← S.hAB]; abel
  rw [hBA, S.hCA] at e
  simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc] at e
  exact sub_eq_zero.mp (by rw [e]; module)

lemma Cas_comm_B : S.Cas * S.B = S.B * S.Cas := by
  have e : S.Cas * S.B - S.B * S.Cas = S.A * (S.A * S.B - S.B * S.A) + (S.A * S.B - S.B * S.A) * S.A
      + S.C * (S.C * S.B - S.B * S.C) + (S.C * S.B - S.B * S.C) * S.C := by
    simp only [Cas]; noncomm_ring
  have hCB : S.C * S.B - S.B * S.C = -((2 * Complex.I) • S.A) := by rw [← S.hBC]; abel
  rw [hCB, S.hAB] at e
  simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc] at e
  exact sub_eq_zero.mp (by rw [e]; module)

lemma Cas_herm : S.Cas.IsHermitian := by
  unfold Cas IsHermitian
  simp only [conjTranspose_add, conjTranspose_mul, S.hA.eq, S.hB.eq, S.hC.eq]

lemma Lp_herm : S.Lpᴴ = S.Lm := by
  simp only [Lp, Lm, conjTranspose_add, conjTranspose_smul, S.hA.eq, S.hB.eq]
  rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, sub_eq_add_neg]

lemma Lm_herm : S.Lmᴴ = S.Lp := by
  rw [← S.Lp_herm, conjTranspose_conjTranspose]

lemma Cas_Lp : S.Cas * S.Lp = S.Lp * S.Cas := by
  simp only [Lp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, S.Cas_comm_A, S.Cas_comm_B]

lemma Cas_Lm : S.Cas * S.Lm = S.Lm * S.Cas := by
  simp only [Lm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, S.Cas_comm_A, S.Cas_comm_B]

lemma Lp_add_Lm : S.Lp + S.Lm = (2 : ℂ) • S.A := by
  simp only [Lp, Lm]; module

lemma Lp_sub_Lm : S.Lp - S.Lm = (2 * Complex.I) • S.B := by
  simp only [Lp, Lm]; module

variable {S}

lemma C_Lp_vec {x : Vc d} {c : ℝ} (hx : S.C *ᵥ x = (c : ℂ) • x) :
    S.C *ᵥ (S.Lp *ᵥ x) = ((c + 2 : ℝ) : ℂ) • (S.Lp *ᵥ x) := by
  rw [mulVec_mulVec, S.C_Lp, add_mulVec, ← mulVec_mulVec, hx, mulVec_smul, smul_mulVec]
  push_cast; module

lemma C_Lm_vec {x : Vc d} {c : ℝ} (hx : S.C *ᵥ x = (c : ℂ) • x) :
    S.C *ᵥ (S.Lm *ᵥ x) = ((c - 2 : ℝ) : ℂ) • (S.Lm *ᵥ x) := by
  rw [mulVec_mulVec, S.C_Lm, sub_mulVec, ← mulVec_mulVec, hx, mulVec_smul, smul_mulVec]
  push_cast; module

lemma Cas_Lp_vec {x : Vc d} {L : ℂ} (hx : S.Cas *ᵥ x = L • x) :
    S.Cas *ᵥ (S.Lp *ᵥ x) = L • (S.Lp *ᵥ x) := by
  rw [mulVec_mulVec, S.Cas_Lp, ← mulVec_mulVec, hx, mulVec_smul]

lemma Cas_Lm_vec {x : Vc d} {L : ℂ} (hx : S.Cas *ᵥ x = L • x) :
    S.Cas *ᵥ (S.Lm *ᵥ x) = L • (S.Lm *ᵥ x) := by
  rw [mulVec_mulVec, S.Cas_Lm, ← mulVec_mulVec, hx, mulVec_smul]

lemma LmLp_vec {x : Vc d} {L c : ℝ} (hL : S.Cas *ᵥ x = (L : ℂ) • x) (hc : S.C *ᵥ x = (c : ℂ) • x) :
    S.Lm *ᵥ (S.Lp *ᵥ x) = ((L - c ^ 2 - 2 * c : ℝ) : ℂ) • x := by
  rw [mulVec_mulVec, S.Lm_Lp, sub_mulVec, sub_mulVec, hL, ← mulVec_mulVec, hc, mulVec_smul, hc,
    smul_mulVec, hc]
  push_cast; module

lemma LpLm_vec {x : Vc d} {L c : ℝ} (hL : S.Cas *ᵥ x = (L : ℂ) • x) (hc : S.C *ᵥ x = (c : ℂ) • x) :
    S.Lp *ᵥ (S.Lm *ᵥ x) = ((L - c ^ 2 + 2 * c : ℝ) : ℂ) • x := by
  rw [mulVec_mulVec, S.Lp_Lm, add_mulVec, sub_mulVec, hL, ← mulVec_mulVec, hc, mulVec_smul, hc,
    smul_mulVec, hc]
  push_cast; module

lemma ip_Lp (x y : Vc d) : star (S.Lp *ᵥ x) ⬝ᵥ (S.Lp *ᵥ y) = star x ⬝ᵥ (S.Lm *ᵥ (S.Lp *ᵥ y)) := by
  rw [ip_adj S.Lm x, S.Lm_herm]

lemma ip_Lm (x y : Vc d) : star (S.Lm *ᵥ x) ⬝ᵥ (S.Lm *ᵥ y) = star x ⬝ᵥ (S.Lp *ᵥ (S.Lm *ᵥ y)) := by
  rw [ip_adj S.Lp x, S.Lp_herm]

def kap (j m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (4 * ((j : ℝ) - i) * ((j : ℝ) + i + 1))
def Nk (j k : ℕ) : ℝ := ∏ i ∈ Finset.range k, (4 * ((i : ℝ) + 1) * (2 * (j : ℝ) - i))
def Lj (j : ℕ) : ℝ := 4 * (j : ℝ) * ((j : ℝ) + 1)

lemma kap_succ (j m : ℕ) : kap j (m + 1) = kap j m * (4 * ((j : ℝ) - m) * ((j : ℝ) + m + 1)) := by
  simp [kap, Finset.prod_range_succ]

lemma Nk_succ (j k : ℕ) : Nk j (k + 1) = Nk j k * (4 * ((k : ℝ) + 1) * (2 * (j : ℝ) - k)) := by
  simp [Nk, Finset.prod_range_succ]

lemma yv_succ (m : ℕ) (v : Vc d) : (S.Lm ^ (m + 1)) *ᵥ v = S.Lm *ᵥ ((S.Lm ^ m) *ᵥ v) := by
  rw [pow_succ', ← mulVec_mulVec]

lemma C_yv {v : Vc d} (hv : S.C *ᵥ v = 0) (m : ℕ) :
    S.C *ᵥ ((S.Lm ^ m) *ᵥ v) = ((-2 * (m : ℝ) : ℝ) : ℂ) • ((S.Lm ^ m) *ᵥ v) := by
  induction m with
  | zero => simp [hv]
  | succ m ih =>
    rw [yv_succ, C_Lm_vec ih]; congr 2; push_cast; ring

lemma Cas_yv {v : Vc d} {L : ℂ} (hL : S.Cas *ᵥ v = L • v) (m : ℕ) :
    S.Cas *ᵥ ((S.Lm ^ m) *ᵥ v) = L • ((S.Lm ^ m) *ᵥ v) := by
  induction m with
  | zero => simpa using hL
  | succ m ih => rw [yv_succ, Cas_Lm_vec ih]

lemma ip_yv_succ {j : ℕ} {v v' : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v)
    (m : ℕ) : star ((S.Lm ^ (m + 1)) *ᵥ v') ⬝ᵥ ((S.Lm ^ (m + 1)) *ᵥ v) =
      ((4 * ((j : ℝ) - m) * ((j : ℝ) + m + 1) : ℝ) : ℂ) *
        (star ((S.Lm ^ m) *ᵥ v') ⬝ᵥ ((S.Lm ^ m) *ᵥ v)) := by
  rw [yv_succ, yv_succ, ip_Lm, LpLm_vec (Cas_yv hL m) (C_yv hv m), ip_smul_right]
  congr 2; unfold Lj; ring

lemma ip_yv {j : ℕ} {v v' : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v)
    (m : ℕ) : star ((S.Lm ^ m) *ᵥ v') ⬝ᵥ ((S.Lm ^ m) *ᵥ v) = (kap j m : ℂ) * (star v' ⬝ᵥ v) := by
  induction m with
  | zero => simp [kap]
  | succ m ih => rw [ip_yv_succ hv hL, ih, kap_succ]; push_cast; ring

lemma yv_top {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    (S.Lm ^ (j + 1)) *ᵥ v = 0 := by
  apply ip_self_eq_zero.mp
  rw [ip_yv_succ hv hL]; simp

lemma Lp_yv {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v)
    (m : ℕ) : S.Lp *ᵥ ((S.Lm ^ (m + 1)) *ᵥ v) =
      ((4 * ((j : ℝ) - m) * ((j : ℝ) + m + 1) : ℝ) : ℂ) • ((S.Lm ^ m) *ᵥ v) := by
  rw [yv_succ, LpLm_vec (Cas_yv hL m) (C_yv hv m)]
  congr 2; unfold Lj; ring

lemma LpPow_yv {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v)
    (m : ℕ) : (S.Lp ^ m) *ᵥ ((S.Lm ^ m) *ᵥ v) = (kap j m : ℂ) • v := by
  induction m with
  | zero => simp [kap]
  | succ m ih =>
    rw [pow_succ, ← mulVec_mulVec, Lp_yv hv hL, mulVec_smul, ih, smul_smul, kap_succ]
    push_cast; ring_nf

variable (S) in
def uv (j k : ℕ) (v : Vc d) : Vc d := (S.Lp ^ k) *ᵥ ((S.Lm ^ j) *ᵥ v)

lemma uv_succ (j k : ℕ) (v : Vc d) : S.uv j (k + 1) v = S.Lp *ᵥ S.uv j k v := by
  simp only [uv]; rw [pow_succ', ← mulVec_mulVec]

lemma C_uv {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (k : ℕ) :
    S.C *ᵥ S.uv j k v = ((2 * (k : ℝ) - 2 * j : ℝ) : ℂ) • S.uv j k v := by
  induction k with
  | zero => simp only [uv, pow_zero, one_mulVec]; rw [C_yv hv j]; congr 2; push_cast; ring
  | succ k ih => rw [uv_succ, C_Lp_vec ih]; congr 2; push_cast; ring

lemma Cas_uv {j : ℕ} {v : Vc d} {L : ℂ} (hL : S.Cas *ᵥ v = L • v) (k : ℕ) :
    S.Cas *ᵥ S.uv j k v = L • S.uv j k v := by
  induction k with
  | zero => simp only [uv, pow_zero, one_mulVec]; exact Cas_yv hL j
  | succ k ih => rw [uv_succ, Cas_Lp_vec ih]

lemma Lm_uv_succ {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v)
    (k : ℕ) : S.Lm *ᵥ S.uv j (k + 1) v = ((4 * ((k : ℝ) + 1) * (2 * (j : ℝ) - k) : ℝ) : ℂ) • S.uv j k v := by
  rw [uv_succ, LmLp_vec (Cas_uv hL k) (C_uv hv k)]
  congr 2; unfold Lj; ring

lemma Lm_uv_zero {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    S.Lm *ᵥ S.uv j 0 v = 0 := by
  simp only [uv, pow_zero, one_mulVec]; rw [← yv_succ]; exact yv_top hv hL

lemma ip_uv_succ {j : ℕ} {v v' : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v)
    (k : ℕ) : star (S.uv j (k + 1) v') ⬝ᵥ S.uv j (k + 1) v =
      ((4 * ((k : ℝ) + 1) * (2 * (j : ℝ) - k) : ℝ) : ℂ) * (star (S.uv j k v') ⬝ᵥ S.uv j k v) := by
  rw [uv_succ, uv_succ, ip_Lp, ← uv_succ, Lm_uv_succ hv hL, ip_smul_right]

lemma ip_uv {j : ℕ} {v v' : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v)
    (k : ℕ) : star (S.uv j k v') ⬝ᵥ S.uv j k v = (Nk j k : ℂ) * (kap j j : ℂ) * (star v' ⬝ᵥ v) := by
  induction k with
  | zero => simp only [uv, pow_zero, one_mulVec]; rw [ip_yv hv hL]; simp [Nk]
  | succ k ih => rw [ip_uv_succ hv hL, ih, Nk_succ]; push_cast; ring

lemma uv_top {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    S.uv j (2 * j + 1) v = 0 := by
  apply ip_self_eq_zero.mp
  rw [ip_uv_succ hv hL]; push_cast; simp

lemma ip_uv_ne {j : ℕ} {v v' : Vc d} (hv : S.C *ᵥ v = 0) (hv' : S.C *ᵥ v' = 0) {k l : ℕ}
    (hkl : k ≠ l) : star (S.uv j k v') ⬝ᵥ S.uv j l v = 0 := by
  apply ip_eig_orth S.hC (C_uv hv' k) (C_uv hv l)
  intro h; apply hkl; exact_mod_cast (by linarith : (k : ℝ) = l)

lemma uv_j {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    S.uv j j v = (kap j j : ℂ) • v := LpPow_yv hv hL j

lemma ip_uv_v {j : ℕ} {v v' : Vc d} (hv : S.C *ᵥ v = 0) (hv' : S.C *ᵥ v' = 0) {k : ℕ}
    (hk : k ≠ j) : star (S.uv j k v') ⬝ᵥ v = 0 := by
  apply ip_eig_orth S.hC (C_uv hv' k) (b := 0) (by simpa using hv)
  intro h; apply hk; exact_mod_cast (by linarith : (k : ℝ) = j)

noncomputable def dco (σ : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (k + 2) => -σ * dco σ j k / (4 * ((k : ℝ) + 2) * (2 * (j : ℝ) - k - 1))

lemma sum_shift {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) (hf : f n = 0) :
    ∑ x ∈ Finset.range n, f x = ∑ k ∈ Finset.range n, f (k + 1) + f 0 := by
  rw [← Finset.sum_range_succ', Finset.sum_range_succ, hf, add_zero]

lemma dco_one (σ : ℝ) (j : ℕ) : dco σ j 1 = 0 := rfl

lemma dco_add_two (σ : ℝ) (j k : ℕ) :
    dco σ j (k + 2) = -σ * dco σ j k / (4 * ((k : ℝ) + 2) * (2 * (j : ℝ) - k - 1)) := rfl

lemma dco_odd (σ : ℝ) (j i : ℕ) : dco σ j (2 * i + 1) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, dco_add_two, ih]; simp

lemma dco_rec {σ : ℝ} (hσ : σ ^ 2 = 1) (j k : ℕ) :
    dco σ j k + σ * (4 * ((k : ℝ) + 2) * (2 * (j : ℝ) - k - 1)) * dco σ j (k + 2) = 0 := by
  by_cases h : (2 * (j : ℝ) - k - 1) = 0
  · have hk : k + 1 = 2 * j := by exact_mod_cast (by linarith : (k : ℝ) + 1 = 2 * j)
    obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 1 := ⟨j - 1, by omega⟩
    rw [dco_odd, h]; ring
  · have hX : (4 * ((k : ℝ) + 2) * (2 * (j : ℝ) - k - 1)) ≠ 0 := by
      have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      exact mul_ne_zero (by positivity) h
    rw [dco_add_two]
    have e : σ * (4 * ((k : ℝ) + 2) * (2 * (j : ℝ) - k - 1)) *
        (-σ * dco σ j k / (4 * ((k : ℝ) + 2) * (2 * (j : ℝ) - k - 1))) = -(σ ^ 2) * dco σ j k := by
      field_simp
    rw [e, hσ]; ring

variable (S) in
noncomputable def Amat (σ : ℝ) (j : ℕ) : Mt d :=
  ∑ k ∈ Finset.range (2 * j + 1), ((dco σ j k : ℝ) : ℂ) • (S.Lp ^ k * S.Lm ^ j)

lemma Amat_vec (σ : ℝ) (j : ℕ) (v : Vc d) :
    S.Amat σ j *ᵥ v = ∑ k ∈ Finset.range (2 * j + 1), ((dco σ j k : ℝ) : ℂ) • S.uv j k v := by
  simp only [Amat, sum_mulVec, smul_mulVec, uv, ← mulVec_mulVec]

lemma Amat_null {σ : ℝ} (hσ : σ ^ 2 = 1) {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0)
    (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    (S.Lp + (σ : ℂ) • S.Lm) *ᵥ (S.Amat σ j *ᵥ v) = 0 := by
  rw [Amat_vec, add_mulVec, smul_mulVec, mulVec_sum, mulVec_sum]
  have hP : ∑ k ∈ Finset.range (2 * j + 1), S.Lp *ᵥ (((dco σ j k : ℝ) : ℂ) • S.uv j k v) =
      ∑ k ∈ Finset.range (2 * j), ((dco σ j k : ℝ) : ℂ) • S.uv j (k + 1) v := by
    rw [Finset.sum_range_succ, mulVec_smul, ← uv_succ, uv_top hv hL, smul_zero, add_zero]
    exact Finset.sum_congr rfl (fun k _ => by rw [mulVec_smul, uv_succ])
  have hM : ∑ k ∈ Finset.range (2 * j + 1), S.Lm *ᵥ (((dco σ j k : ℝ) : ℂ) • S.uv j k v) =
      ∑ k ∈ Finset.range (2 * j), ((dco σ j (k + 2) * (4 * ((k : ℝ) + 2) * (2 * (j : ℝ) - k - 1)) : ℝ) : ℂ)
        • S.uv j (k + 1) v := by
    rw [Finset.sum_range_succ']
    simp only [mulVec_smul, Lm_uv_succ hv hL, Lm_uv_zero hv hL, smul_zero, add_zero, smul_smul]
    rw [sum_shift (2 * j) _ (by push_cast; simp)]
    rw [show (0 : ℕ) + 1 = 1 from rfl, dco_one]; simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Complex.ofReal_mul]; congr 2; push_cast; ring
  rw [hP, hM, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  rw [smul_smul, ← add_smul]
  have := dco_rec hσ j k
  have h2 : ((dco σ j k : ℝ) : ℂ) + (σ : ℂ) * ((dco σ j (k + 2) * (4 * ((k : ℝ) + 2) *
      (2 * (j : ℝ) - k - 1)) : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero]
    congr 1; linear_combination this
  rw [h2, zero_smul]

lemma A_Amat {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    S.A *ᵥ (S.Amat 1 j *ᵥ v) = 0 := by
  have h := Amat_null (σ := 1) (by norm_num) hv hL
  rw [Complex.ofReal_one, one_smul, S.Lp_add_Lm, smul_mulVec] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

lemma B_Amat {j : ℕ} {v : Vc d} (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    S.B *ᵥ (S.Amat (-1) j *ᵥ v) = 0 := by
  have h := Amat_null (σ := -1) (by norm_num) hv hL
  rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← sub_eq_add_neg, S.Lp_sub_Lm,
    smul_mulVec] at h
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

lemma Cas_Amat {σ : ℝ} {j : ℕ} {v : Vc d} {L : ℂ} (hL : S.Cas *ᵥ v = L • v) :
    S.Cas *ᵥ (S.Amat σ j *ᵥ v) = L • (S.Amat σ j *ᵥ v) := by
  rw [Amat_vec, mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mulVec_smul, Cas_uv hL, smul_comm]

noncomputable def Gram (σ τ : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 * j + 1), dco σ j k * dco τ j k * Nk j k

lemma ip_Amat {σ τ : ℝ} {j : ℕ} {v v' : Vc d} (hv : S.C *ᵥ v = 0) (hv' : S.C *ᵥ v' = 0)
    (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    star (S.Amat σ j *ᵥ v') ⬝ᵥ (S.Amat τ j *ᵥ v) =
      (Gram σ τ j : ℂ) * (kap j j : ℂ) * (star v' ⬝ᵥ v) := by
  rw [Amat_vec, Amat_vec, star_sum, sum_dotProduct]
  simp_rw [dotProduct_sum]
  have key : ∀ k ∈ Finset.range (2 * j + 1),
      ∑ l ∈ Finset.range (2 * j + 1), star (((dco σ j k : ℝ) : ℂ) • S.uv j k v') ⬝ᵥ
        (((dco τ j l : ℝ) : ℂ) • S.uv j l v) =
      ((dco σ j k * dco τ j k * Nk j k : ℝ) : ℂ) * (kap j j : ℂ) * (star v' ⬝ᵥ v) := by
    intro k hk
    rw [Finset.sum_eq_single_of_mem k hk]
    · rw [ip_smul_left, ip_smul_right, ip_uv hv hL, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    · intro l _ hlk
      rw [ip_smul_left, ip_smul_right, ip_uv_ne hv hv' (Ne.symm hlk)]; simp
  rw [Finset.sum_congr rfl key, Gram, ← Finset.sum_mul, ← Finset.sum_mul]
  push_cast; rfl

lemma ip_Amat_v {σ : ℝ} {j : ℕ} {v v' : Vc d} (hv : S.C *ᵥ v = 0) (hv' : S.C *ᵥ v' = 0)
    (hL' : S.Cas *ᵥ v' = ((Lj j : ℝ) : ℂ) • v') :
    star (S.Amat σ j *ᵥ v') ⬝ᵥ v = ((dco σ j j * kap j j : ℝ) : ℂ) * (star v' ⬝ᵥ v) := by
  rw [Amat_vec, star_sum, sum_dotProduct]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · rw [ip_smul_left, uv_j hv' hL', ip_smul_left]
    simp only [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  · intro k _ hk
    rw [ip_smul_left, ip_uv_v hv hv' hk, mul_zero]

lemma proj_kill {E X : Mt d} (hE : IsProj E X) (hX : X.IsHermitian) {y : Vc d} {c : ℂ}
    (hy : X *ᵥ y = c • y) (hc : c ≠ 0) : E *ᵥ y = 0 := by
  have h1 : E * X = 0 := by
    have := congrArg conjTranspose hE.XE_mat
    simpa [conjTranspose_mul, hE.herm.eq, hX.eq] using this
  have h2 : c • (E *ᵥ y) = 0 := by
    rw [← mulVec_smul, ← hy, mulVec_mulVec, h1, zero_mulVec]
  exact (smul_eq_zero.mp h2).resolve_left hc

lemma EC_Amat {EC : Mt d} (hEC : IsProj EC S.C) {σ : ℝ} {j : ℕ} {v : Vc d}
    (hv : S.C *ᵥ v = 0) (hL : S.Cas *ᵥ v = ((Lj j : ℝ) : ℂ) • v) :
    EC *ᵥ (S.Amat σ j *ᵥ v) = ((dco σ j j * kap j j : ℝ) : ℂ) • v := by
  rw [Amat_vec, mulVec_sum]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · rw [mulVec_smul, uv_j hv hL, mulVec_smul, hEC.E_of_ker hv, smul_smul]; push_cast; ring_nf
  · intro k _ hk
    rw [mulVec_smul, proj_kill hEC S.hC (C_uv hv k), smul_zero]
    intro h; apply hk
    have : (2 * (k : ℝ) - 2 * j) = 0 := by exact_mod_cast h
    exact_mod_cast (by linarith : (k : ℝ) = j)

end SU2

structure Data (d : ℕ) where
  S : SU2 d
  U : Mt d
  EA : Mt d
  EB : Mt d
  EC : Mt d
  hU1 : star U * U = 1
  hU2 : U * star U = 1
  hUA : U * S.A * star U = S.B
  hUB : U * S.B * star U = S.C
  hUC : U * S.C * star U = S.A
  pA : IsProj EA S.A
  pB : IsProj EB S.B
  pC : IsProj EC S.C

namespace Data

variable (D : Data d)

lemma U_left {X Y : Mt d} (h : D.U * X * star D.U = Y) : D.U * X = Y * D.U := by
  rw [← h, mul_assoc, mul_assoc, D.hU1, mul_one]

lemma Ustar_left {X Y : Mt d} (h : D.U * X * star D.U = Y) : X * star D.U = star D.U * Y := by
  rw [← h, ← mul_assoc, ← mul_assoc, D.hU1, one_mul]

lemma U_Cas : D.U * D.S.Cas = D.S.Cas * D.U := by
  have hA := D.U_left D.hUA; have hB := D.U_left D.hUB; have hC := D.U_left D.hUC
  calc D.U * D.S.Cas = D.U * D.S.A * D.S.A + D.U * D.S.B * D.S.B + D.U * D.S.C * D.S.C := by
        simp only [SU2.Cas, mul_add, mul_assoc]
    _ = D.S.B * D.U * D.S.A + D.S.C * D.U * D.S.B + D.S.A * D.U * D.S.C := by rw [hA, hB, hC]
    _ = D.S.B * (D.U * D.S.A) + D.S.C * (D.U * D.S.B) + D.S.A * (D.U * D.S.C) := by
        simp only [mul_assoc]
    _ = D.S.B * (D.S.B * D.U) + D.S.C * (D.S.C * D.U) + D.S.A * (D.S.A * D.U) := by
        rw [hA, hB, hC]
    _ = D.S.Cas * D.U := by simp only [SU2.Cas, add_mul, mul_assoc]; abel

lemma conj_proj {E X Y : Mt d} (hE : IsProj E X) (hXY : D.U * X * star D.U = Y) :
    IsProj (D.U * E * star D.U) Y where
  idem := by
    calc D.U * E * star D.U * (D.U * E * star D.U) = D.U * E * (star D.U * D.U) * E * star D.U := by
          noncomm_ring
      _ = D.U * E * star D.U := by rw [D.hU1, mul_one, mul_assoc D.U E E, hE.idem]
  herm := by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, hE.herm.eq, ← star_eq_conjTranspose, star_star,
      ← star_eq_conjTranspose, mul_assoc]
  fix := by
    intro v
    have e1 : (D.U * E * star D.U) *ᵥ v = v ↔ E *ᵥ (star D.U *ᵥ v) = star D.U *ᵥ v := by
      constructor
      · intro h
        have := congrArg (fun w => star D.U *ᵥ w) h
        simp only [mulVec_mulVec] at this
        rw [show star D.U * (D.U * E * star D.U) = (star D.U * D.U) * E * star D.U by noncomm_ring,
          D.hU1, one_mul] at this
        rw [mulVec_mulVec]; exact this
      · intro h
        rw [← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_mulVec, D.hU2, one_mulVec]
    rw [e1, hE.fix, ← hXY]
    constructor
    · intro h; rw [← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero]
    · intro h
      have := congrArg (fun w => star D.U *ᵥ w) h
      simp only [mulVec_mulVec, mulVec_zero] at this
      rw [show star D.U * (D.U * X * star D.U) = (star D.U * D.U) * X * star D.U by noncomm_ring,
        D.hU1, one_mul] at this
      rw [mulVec_mulVec]; exact this

lemma UEA : D.U * D.EA * star D.U = D.EB := proj_unique (D.conj_proj D.pA D.hUA) D.pB
lemma UEB : D.U * D.EB * star D.U = D.EC := proj_unique (D.conj_proj D.pB D.hUB) D.pC
lemma UEC : D.U * D.EC * star D.U = D.EA := proj_unique (D.conj_proj D.pC D.hUC) D.pA

lemma EA_Cas : D.S.Cas * D.EA = D.EA * D.S.Cas := D.pA.comm D.S.Cas_herm D.S.Cas_comm_A
lemma EB_Cas : D.S.Cas * D.EB = D.EB * D.S.Cas := D.pB.comm D.S.Cas_herm D.S.Cas_comm_B
lemma EC_Cas : D.S.Cas * D.EC = D.EC * D.S.Cas := D.pC.comm D.S.Cas_herm D.S.Cas_comm_C

def InK (X : Mt d) (L : ℂ) (y : Vc d) : Prop := X *ᵥ y = 0 ∧ D.S.Cas *ᵥ y = L • y

lemma U_mapsC {L : ℂ} {y : Vc d} (h : D.InK D.S.C L y) : D.InK D.S.A L (D.U *ᵥ y) := by
  refine ⟨?_, ?_⟩
  · rw [mulVec_mulVec, ← D.U_left D.hUC, ← mulVec_mulVec, h.1, mulVec_zero]
  · rw [mulVec_mulVec, ← D.U_Cas, ← mulVec_mulVec, h.2, mulVec_smul]

lemma U_mapsA {L : ℂ} {y : Vc d} (h : D.InK D.S.A L y) : D.InK D.S.B L (D.U *ᵥ y) := by
  refine ⟨?_, ?_⟩
  · rw [mulVec_mulVec, ← D.U_left D.hUA, ← mulVec_mulVec, h.1, mulVec_zero]
  · rw [mulVec_mulVec, ← D.U_Cas, ← mulVec_mulVec, h.2, mulVec_smul]

lemma U_mapsB {L : ℂ} {y : Vc d} (h : D.InK D.S.B L y) : D.InK D.S.C L (D.U *ᵥ y) := by
  refine ⟨?_, ?_⟩
  · rw [mulVec_mulVec, ← D.U_left D.hUB, ← mulVec_mulVec, h.1, mulVec_zero]
  · rw [mulVec_mulVec, ← D.U_Cas, ← mulVec_mulVec, h.2, mulVec_smul]

lemma Ustar_Cas : star D.U * D.S.Cas = D.S.Cas * star D.U := by
  calc star D.U * D.S.Cas = star D.U * D.S.Cas * (D.U * star D.U) := by rw [D.hU2, mul_one]
    _ = star D.U * (D.S.Cas * D.U) * star D.U := by noncomm_ring
    _ = star D.U * (D.U * D.S.Cas) * star D.U := by rw [D.U_Cas]
    _ = (star D.U * D.U) * D.S.Cas * star D.U := by noncomm_ring
    _ = D.S.Cas * star D.U := by rw [D.hU1, one_mul]

lemma Ustar_maps {X Y : Mt d} (hXY : D.U * X * star D.U = Y) {L : ℂ} {y : Vc d}
    (h : D.InK Y L y) : D.InK X L (star D.U *ᵥ y) := by
  refine ⟨?_, ?_⟩
  · rw [mulVec_mulVec, D.Ustar_left hXY, ← mulVec_mulVec, h.1, mulVec_zero]
  · rw [mulVec_mulVec, ← D.Ustar_Cas, ← mulVec_mulVec, h.2, mulVec_smul]

lemma U_inj {x y : Vc d} (h : D.U *ᵥ x = D.U *ᵥ y) : x = y := by
  have := congrArg (fun w => star D.U *ᵥ w) h
  simpa only [mulVec_mulVec, D.hU1, one_mulVec] using this

lemma UUstar (y : Vc d) : D.U *ᵥ (star D.U *ᵥ y) = y := by
  rw [mulVec_mulVec, D.hU2, one_mulVec]

lemma E_mapsK {E X : Mt d} (hE : IsProj E X) (hc : D.S.Cas * E = E * D.S.Cas) {L : ℂ} {y : Vc d}
    (hy : D.S.Cas *ᵥ y = L • y) : D.InK X L (E *ᵥ y) :=
  ⟨hE.X_E y, by rw [mulVec_mulVec, hc, ← mulVec_mulVec, hy, mulVec_smul]⟩

lemma proj_char {E X : Mt d} (hE : IsProj E X) (hc : D.S.Cas * E = E * D.S.Cas) {L : ℂ}
    {y x : Vc d} (hy : D.S.Cas *ᵥ y = L • y) (hx : D.InK X L x)
    (horth : ∀ z, D.InK X L z → star z ⬝ᵥ (y - x) = 0) : E *ᵥ y = x := by
  have hEy := D.E_mapsK hE hc hy
  set e := E *ᵥ y - x
  have he : D.InK X L e := by
    refine ⟨?_, ?_⟩
    · simp only [e, mulVec_sub, hEy.1, hx.1, sub_zero]
    · simp only [e, mulVec_sub, hEy.2, hx.2, smul_sub]
  have h1 : star e ⬝ᵥ (y - E *ᵥ y) = 0 := by
    rw [dotProduct_sub, hE.ip_E, hE.E_of_ker he.1, sub_self]
  have h2 := horth e he
  have hsplit : e = (y - x) - (y - E *ᵥ y) := by simp only [e]; abel
  have h3 : star e ⬝ᵥ e = 0 := by
    have : star e ⬝ᵥ e = star e ⬝ᵥ ((y - x) - (y - E *ᵥ y)) := congrArg (fun w => star e ⬝ᵥ w) hsplit
    rw [this, dotProduct_sub, h2, h1, sub_zero]
  have : e = 0 := dotProduct_star_self_eq_zero.mp h3
  exact sub_eq_zero.mp this

end Data

lemma kap_pos (j : ℕ) : 0 < SU2.kap j j := by
  unfold SU2.kap
  apply Finset.prod_pos
  intro i hi
  have hi' : (i : ℝ) < j := by exact_mod_cast Finset.mem_range.mp hi
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)

lemma Nk_nonneg {j k : ℕ} (hk : k ≤ 2 * j + 1) : 0 ≤ SU2.Nk j k := by
  unfold SU2.Nk
  apply Finset.prod_nonneg
  intro i hi
  have hi' : (i : ℝ) ≤ 2 * j := by
    have := Finset.mem_range.mp hi; exact_mod_cast (by omega : i ≤ 2 * j)
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  apply mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)

lemma Gram_ge_one (σ : ℝ) (j : ℕ) : 1 ≤ SU2.Gram σ σ j := by
  unfold SU2.Gram
  have h := Finset.single_le_sum (s := Finset.range (2 * j + 1))
    (f := fun k => SU2.dco σ j k * SU2.dco σ j k * SU2.Nk j k)
    (fun k hk => mul_nonneg (mul_self_nonneg _) (Nk_nonneg (by
      have := Finset.mem_range.mp hk; omega))) (Finset.mem_range.mpr (by omega : 0 < 2 * j + 1))
  simpa [SU2.dco, SU2.Nk] using h

lemma dco_sq {σ : ℝ} (hσ : σ ^ 2 = 1) (j k : ℕ) : SU2.dco σ j k ^ 2 = SU2.dco 1 j k ^ 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [SU2.dco_add_two, SU2.dco_add_two, div_pow, div_pow]
      congr 1
      have := ih k (by omega)
      calc (-σ * SU2.dco σ j k) ^ 2 = σ ^ 2 * SU2.dco σ j k ^ 2 := by ring
        _ = (-1 * SU2.dco 1 j k) ^ 2 := by rw [hσ, this]; ring

lemma Gram_sq {σ : ℝ} (hσ : σ ^ 2 = 1) (j : ℕ) : SU2.Gram σ σ j = SU2.Gram 1 1 j := by
  unfold SU2.Gram
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← sq, ← sq, dco_sq hσ]

namespace Data

variable (D : Data d)

def Ksub (X : Mt d) (L : ℂ) : Submodule ℂ (Vc d) :=
  LinearMap.ker (Matrix.mulVecLin X) ⊓ LinearMap.ker (Matrix.mulVecLin (D.S.Cas - L • (1 : Mt d)))

lemma mem_Ksub {X : Mt d} {L : ℂ} {y : Vc d} : y ∈ D.Ksub X L ↔ D.InK X L y := by
  simp only [Ksub, InK, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec,
    smul_mulVec, one_mulVec, sub_eq_zero]

def linK (M X Y : Mt d) (L : ℂ) (h : ∀ y, D.InK X L y → D.InK Y L (M *ᵥ y)) :
    D.Ksub X L →ₗ[ℂ] D.Ksub Y L :=
  LinearMap.codRestrict (D.Ksub Y L) ((Matrix.mulVecLin M).domRestrict (D.Ksub X L))
    (fun y => D.mem_Ksub.mpr (h _ (D.mem_Ksub.mp y.2)))

lemma linK_inj {M X Y : Mt d} {L : ℂ} (h : ∀ y, D.InK X L y → D.InK Y L (M *ᵥ y))
    (hinj : ∀ y, D.InK X L y → M *ᵥ y = 0 → y = 0) : Function.Injective (D.linK M X Y L h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h1 : M *ᵥ (y : Vc d) = 0 := by
    have := congrArg Subtype.val hy; simpa [linK] using this
  exact Subtype.ext (hinj _ (D.mem_Ksub.mp y.2) h1)

lemma U_kill {y : Vc d} (h : D.U *ᵥ y = 0) : y = 0 := D.U_inj (by rw [h, mulVec_zero])

lemma finrank_chain (L : ℂ) :
    Module.finrank ℂ (D.Ksub D.S.A L) ≤ Module.finrank ℂ (D.Ksub D.S.C L) ∧
    Module.finrank ℂ (D.Ksub D.S.B L) ≤ Module.finrank ℂ (D.Ksub D.S.C L) ∧
    Module.finrank ℂ (D.Ksub D.S.A L) ≤ Module.finrank ℂ (D.Ksub D.S.B L) := by
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (D.linK_inj (M := D.U) (X := D.S.A) (Y := D.S.B) (L := L) (fun y hy => D.U_mapsA hy)
      (fun y _ h => D.U_kill h))
  have h2 := LinearMap.finrank_le_finrank_of_injective
    (D.linK_inj (M := D.U) (X := D.S.B) (Y := D.S.C) (L := L) (fun y hy => D.U_mapsB hy)
      (fun y _ h => D.U_kill h))
  exact ⟨h1.trans h2, h2, h1⟩

lemma Amat_surj {σ : ℝ} {X : Mt d} (hX : X = D.S.A ∨ X = D.S.B) (j : ℕ)
    (hmap : ∀ y, D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) y →
      D.InK X ((SU2.Lj j : ℝ) : ℂ) (D.S.Amat σ j *ᵥ y))
    {y : Vc d} (hy : D.InK X ((SU2.Lj j : ℝ) : ℂ) y) :
    ∃ v, D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) v ∧ y = D.S.Amat σ j *ᵥ v := by
  set L : ℂ := ((SU2.Lj j : ℝ) : ℂ)
  have hinj : ∀ y, D.InK D.S.C L y → D.S.Amat σ j *ᵥ y = 0 → y = 0 := by
    intro y hy h0
    have := SU2.ip_Amat (σ := σ) (τ := σ) hy.1 hy.1 hy.2 (S := D.S) (v := y) (v' := y)
    rw [h0, dotProduct_zero] at this
    have hG : (SU2.Gram σ σ j : ℂ) * (SU2.kap j j : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul, Complex.ofReal_ne_zero]
      exact (mul_pos (by linarith [Gram_ge_one σ j]) (kap_pos j)).ne'
    have h2 : star y ⬝ᵥ y = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hG
      · exact h
    exact dotProduct_star_self_eq_zero.mp h2
  have hi := D.linK_inj (M := D.S.Amat σ j) (X := D.S.C) (Y := X) (L := L) hmap hinj
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  have hch := D.finrank_chain L
  have heq : Module.finrank ℂ (D.Ksub D.S.C L) = Module.finrank ℂ (D.Ksub X L) := by
    rcases hX with rfl | rfl <;> omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi
  obtain ⟨v, hv⟩ := hs ⟨y, D.mem_Ksub.mpr hy⟩
  refine ⟨v, D.mem_Ksub.mp v.2, ?_⟩
  have := congrArg Subtype.val hv
  simpa [linK] using this.symm

end Data

namespace Data

variable (D : Data d)

lemma mapA (j : ℕ) : ∀ y, D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) y →
    D.InK D.S.A ((SU2.Lj j : ℝ) : ℂ) (D.S.Amat 1 j *ᵥ y) :=
  fun _ hy => ⟨SU2.A_Amat hy.1 hy.2, SU2.Cas_Amat hy.2⟩

lemma mapB (j : ℕ) : ∀ y, D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) y →
    D.InK D.S.B ((SU2.Lj j : ℝ) : ℂ) (D.S.Amat (-1) j *ᵥ y) :=
  fun _ hy => ⟨SU2.B_Amat hy.1 hy.2, SU2.Cas_Amat hy.2⟩

lemma Gk_ne (σ : ℝ) (j : ℕ) : (SU2.Gram σ σ j : ℂ) * (SU2.kap j j : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_mul, Complex.ofReal_ne_zero]
  exact (mul_pos (by linarith [Gram_ge_one σ j]) (kap_pos j)).ne'

lemma EA_formula {j : ℕ} {y v : Vc d} (hy : D.S.Cas *ᵥ y = ((SU2.Lj j : ℝ) : ℂ) • y)
    (hv : D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) v) (c : ℂ)
    (hc : ∀ v', D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) v' →
      star (D.S.Amat 1 j *ᵥ v') ⬝ᵥ y = c * (star v' ⬝ᵥ v)) :
    D.EA *ᵥ y = (c / ((SU2.Gram 1 1 j : ℂ) * (SU2.kap j j : ℂ))) • (D.S.Amat 1 j *ᵥ v) := by
  apply D.proj_char D.pA D.EA_Cas hy
  · refine ⟨?_, ?_⟩
    · rw [mulVec_smul, (D.mapA j v hv).1, smul_zero]
    · rw [mulVec_smul, (D.mapA j v hv).2, smul_comm]
  · intro z hz
    obtain ⟨v', hv', rfl⟩ := D.Amat_surj (Or.inl rfl) j (D.mapA j) hz
    rw [dotProduct_sub, hc v' hv', ip_smul_right, SU2.ip_Amat hv.1 hv'.1 hv.2]
    have hG := Gk_ne 1 j
    have hw : ∀ w : ℂ, c / ((SU2.Gram 1 1 j : ℂ) * (SU2.kap j j : ℂ)) *
        ((SU2.Gram 1 1 j : ℂ) * (SU2.kap j j : ℂ) * w) = c * w := fun w => by
      rw [← mul_assoc, div_mul_cancel₀ c hG]
    rw [hw, sub_self]

lemma EB_formula {j : ℕ} {y v : Vc d} (hy : D.S.Cas *ᵥ y = ((SU2.Lj j : ℝ) : ℂ) • y)
    (hv : D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) v) (c : ℂ)
    (hc : ∀ v', D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) v' →
      star (D.S.Amat (-1) j *ᵥ v') ⬝ᵥ y = c * (star v' ⬝ᵥ v)) :
    D.EB *ᵥ y = (c / ((SU2.Gram (-1) (-1) j : ℂ) * (SU2.kap j j : ℂ))) • (D.S.Amat (-1) j *ᵥ v) := by
  apply D.proj_char D.pB D.EB_Cas hy
  · refine ⟨?_, ?_⟩
    · rw [mulVec_smul, (D.mapB j v hv).1, smul_zero]
    · rw [mulVec_smul, (D.mapB j v hv).2, smul_comm]
  · intro z hz
    obtain ⟨v', hv', rfl⟩ := D.Amat_surj (Or.inr rfl) j (D.mapB j) hz
    rw [dotProduct_sub, hc v' hv', ip_smul_right, SU2.ip_Amat hv.1 hv'.1 hv.2]
    have hG := Gk_ne (-1) j
    have hw : ∀ w : ℂ, c / ((SU2.Gram (-1) (-1) j : ℂ) * (SU2.kap j j : ℂ)) *
        ((SU2.Gram (-1) (-1) j : ℂ) * (SU2.kap j j : ℂ) * w) = c * w := fun w => by
      rw [← mul_assoc, div_mul_cancel₀ c hG]
    rw [hw, sub_self]

end Data

noncomputable def qS (σ : ℝ) (j : ℕ) : ℝ :=
  SU2.dco σ j j * SU2.kap j j / (SU2.Gram σ σ j * SU2.kap j j) * (SU2.dco σ j j * SU2.kap j j)

noncomputable def trS (j : ℕ) : ℝ :=
  SU2.dco (-1) j j * SU2.kap j j / (SU2.Gram (-1) (-1) j * SU2.kap j j) *
      (SU2.Gram 1 (-1) j * SU2.kap j j / (SU2.Gram 1 1 j * SU2.kap j j)) * (SU2.dco 1 j j * SU2.kap j j) +
    SU2.dco 1 j j * SU2.kap j j / (SU2.Gram 1 1 j * SU2.kap j j) *
      (SU2.Gram (-1) 1 j * SU2.kap j j / (SU2.Gram (-1) (-1) j * SU2.kap j j)) *
        (SU2.dco (-1) j j * SU2.kap j j)

lemma qS_simp (σ : ℝ) (j : ℕ) : qS σ j = SU2.dco σ j j ^ 2 * SU2.kap j j / SU2.Gram σ σ j := by
  have h1 := (kap_pos j).ne'
  have h2 : SU2.Gram σ σ j ≠ 0 := by linarith [Gram_ge_one σ j]
  unfold qS; field_simp

lemma qS_neg (j : ℕ) : qS (-1) j = qS 1 j := by
  rw [qS_simp, qS_simp, dco_sq (by norm_num), Gram_sq (by norm_num)]

namespace Data

variable (D : Data d)

lemma ECEA {j : ℕ} {v : Vc d} (hv : D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) v) :
    D.EC *ᵥ (D.EA *ᵥ v) = ((qS 1 j : ℝ) : ℂ) • v := by
  rw [D.EA_formula hv.2 hv _ (fun v' hv' => SU2.ip_Amat_v hv.1 hv'.1 hv'.2), mulVec_smul,
    SU2.EC_Amat D.pC hv.1 hv.2, smul_smul]
  congr 1; unfold qS; push_cast; ring

lemma ECEB {j : ℕ} {v : Vc d} (hv : D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) v) :
    D.EC *ᵥ (D.EB *ᵥ v) = ((qS 1 j : ℝ) : ℂ) • v := by
  rw [D.EB_formula hv.2 hv _ (fun v' hv' => SU2.ip_Amat_v hv.1 hv'.1 hv'.2), mulVec_smul,
    SU2.EC_Amat D.pC hv.1 hv.2, smul_smul, ← qS_neg]
  congr 1; unfold qS; push_cast; ring

lemma triple {j : ℕ} {v : Vc d} (hv : D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) v) :
    D.EC *ᵥ (D.EA *ᵥ (D.EB *ᵥ v)) + D.EC *ᵥ (D.EB *ᵥ (D.EA *ᵥ v)) = ((trS j : ℝ) : ℂ) • v := by
  have hbv := D.mapB j v hv
  have hav := D.mapA j v hv
  rw [D.EB_formula hv.2 hv _ (fun v' hv' => SU2.ip_Amat_v hv.1 hv'.1 hv'.2), mulVec_smul,
    D.EA_formula hbv.2 hv _ (fun v' hv' => SU2.ip_Amat hv.1 hv'.1 hv.2), mulVec_smul, mulVec_smul,
    SU2.EC_Amat D.pC hv.1 hv.2,
    D.EA_formula hv.2 hv _ (fun v' hv' => SU2.ip_Amat_v hv.1 hv'.1 hv'.2), mulVec_smul,
    D.EB_formula hav.2 hv _ (fun v' hv' => SU2.ip_Amat hv.1 hv'.1 hv.2), mulVec_smul, mulVec_smul,
    SU2.EC_Amat D.pC hv.1 hv.2, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1; unfold trS; push_cast; ring

end Data

lemma q_two : qS 1 2 = 1 / 4 := by
  norm_num [qS, SU2.dco, SU2.Gram, SU2.Nk, SU2.kap, Finset.sum_range_succ, Finset.prod_range_succ]

lemma tr_two : trS 2 = -1 / 4 := by
  norm_num [trS, SU2.dco, SU2.Gram, SU2.Nk, SU2.kap, Finset.sum_range_succ, Finset.prod_range_succ]

lemma kap_eq_Nk (j : ℕ) : SU2.kap j j = SU2.Nk j j := by
  unfold SU2.kap SU2.Nk
  rw [← Finset.prod_range_reflect (fun i => 4 * ((i : ℝ) + 1) * (2 * (j : ℝ) - i)) j]
  refine Finset.prod_congr rfl (fun m hm => ?_)
  have hm' := Finset.mem_range.mp hm
  obtain ⟨k, rfl⟩ : ∃ k, j = m + 1 + k := ⟨j - m - 1, by omega⟩
  rw [show m + 1 + k - 1 - m = k by omega]
  push_cast; ring

noncomputable def tt (j i : ℕ) : ℝ := SU2.dco 1 j (2 * i) ^ 2 * SU2.Nk j (2 * i)

lemma odd_ne (j i : ℕ) : (2 * (j : ℝ) - 2 * i - 1) ≠ 0 := by
  intro h
  have : (2 * (j : ℤ) - 2 * i - 1) = 0 := by exact_mod_cast h
  omega

lemma tt_step (j i : ℕ) : tt j (i + 1) * ((2 * (i : ℝ) + 2) * (2 * j - 2 * i - 1)) =
    tt j i * ((2 * (i : ℝ) + 1) * (2 * j - 2 * i)) := by
  unfold tt
  have hd : SU2.dco 1 j (2 * i + 1 + 1) * (4 * (2 * (i : ℝ) + 2) * (2 * j - 2 * i - 1)) =
      -SU2.dco 1 j (2 * i) := by
    rw [show 2 * i + 1 + 1 = 2 * i + 2 by ring, SU2.dco_add_two]
    have hX : (4 * (((2 * i : ℕ) : ℝ) + 2) * (2 * (j : ℝ) - ((2 * i : ℕ) : ℝ) - 1)) ≠ 0 := by
      push_cast
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (odd_ne j i)
    rw [show (4 * (2 * (i : ℝ) + 2) * (2 * j - 2 * i - 1)) =
      (4 * (((2 * i : ℕ) : ℝ) + 2) * (2 * (j : ℝ) - ((2 * i : ℕ) : ℝ) - 1)) by push_cast; ring,
      div_mul_cancel₀ _ hX]
    ring
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, SU2.Nk_succ, SU2.Nk_succ]
  push_cast
  linear_combination (SU2.Nk j (2 * i) * ((2 * (i : ℝ) + 1) * (2 * j - 2 * i)) *
    (SU2.dco 1 j (2 * i + 1 + 1) * (4 * (2 * (i : ℝ) + 2) * (2 * j - 2 * i - 1)) -
      SU2.dco 1 j (2 * i))) * hd

lemma tt_nonneg {j i : ℕ} (hi : i ≤ j) : 0 ≤ tt j i :=
  mul_nonneg (sq_nonneg _) (Nk_nonneg (by omega))

lemma tt_ge_mid {m i : ℕ} (hi : i ≤ 2 * m) : tt (2 * m) m ≤ tt (2 * m) i := by
  have dec : ∀ i, i < m → tt (2 * m) (i + 1) ≤ tt (2 * m) i := by
    intro i hi
    have hs := tt_step (2 * m) i
    have hP : 0 < (2 * (i : ℝ) + 2) * (2 * ((2 * m : ℕ) : ℝ) - 2 * i - 1) := by
      have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
      push_cast; apply mul_pos (by positivity); linarith
    have hQP : (2 * (i : ℝ) + 1) * (2 * ((2 * m : ℕ) : ℝ) - 2 * i) ≤
        (2 * (i : ℝ) + 2) * (2 * ((2 * m : ℕ) : ℝ) - 2 * i - 1) := by
      have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
      push_cast; nlinarith
    have h0 := tt_nonneg (j := 2 * m) (i := i) (by omega)
    have h1 := tt_nonneg (j := 2 * m) (i := i + 1) (by omega)
    by_contra hc; push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_left hQP h0]
  have inc : ∀ i, m ≤ i → i < 2 * m → tt (2 * m) i ≤ tt (2 * m) (i + 1) := by
    intro i hi1 hi2
    have hs := tt_step (2 * m) i
    have hP : 0 < (2 * (i : ℝ) + 2) * (2 * ((2 * m : ℕ) : ℝ) - 2 * i - 1) := by
      have : (i : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hi2
      push_cast; apply mul_pos (by positivity); linarith
    have hQP : (2 * (i : ℝ) + 2) * (2 * ((2 * m : ℕ) : ℝ) - 2 * i - 1) ≤
        (2 * (i : ℝ) + 1) * (2 * ((2 * m : ℕ) : ℝ) - 2 * i) := by
      have : (m : ℝ) ≤ i := by exact_mod_cast hi1
      push_cast; nlinarith
    have h0 := tt_nonneg (j := 2 * m) (i := i) (by omega)
    by_contra hc; push_neg at hc
    nlinarith [mul_le_mul_of_nonneg_left hQP h0]
  rcases le_or_gt i m with h | h
  · have key : ∀ n, n ≤ m → tt (2 * m) m ≤ tt (2 * m) (m - n) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have := dec (m - (n + 1)) (by omega)
        rw [show m - (n + 1) + 1 = m - n by omega] at this
        exact (ih (by omega)).trans this
    have := key (m - i) (by omega)
    rwa [show m - (m - i) = i by omega] at this
  · have key : ∀ n, m + n ≤ 2 * m → tt (2 * m) m ≤ tt (2 * m) (m + n) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have := inc (m + n) (by omega) (by omega)
        rw [show m + n + 1 = m + (n + 1) by ring] at this
        exact (ih (by omega)).trans this
    have := key (i - m) (by omega)
    rwa [show m + (i - m) = i by omega] at this

lemma Gram_ge_tt (j : ℕ) : ∑ i ∈ Finset.range (j + 1), tt j i ≤ SU2.Gram 1 1 j := by
  unfold SU2.Gram
  have himg : ∑ i ∈ Finset.range (j + 1), tt j i = ∑ k ∈ (Finset.range (j + 1)).image (fun i => 2 * i),
      SU2.dco 1 j k * SU2.dco 1 j k * SU2.Nk j k := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    exact Finset.sum_congr rfl (fun i _ => by unfold tt; ring)
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
    obtain ⟨i, hi, rfl⟩ := hk; omega
  · intro k hk _
    exact mul_nonneg (mul_self_nonneg _) (Nk_nonneg (by simp at hk; omega))

lemma q_large {m : ℕ} (hm : 4 ≤ m) : qS 1 (2 * m) ≤ 1 / 9 := by
  rw [qS_simp, kap_eq_Nk]
  have hG := Gram_ge_tt (2 * m)
  have hsum : ((2 * m + 1 : ℕ) : ℝ) * tt (2 * m) m ≤ ∑ i ∈ Finset.range (2 * m + 1), tt (2 * m) i := by
    have := Finset.card_nsmul_le_sum (Finset.range (2 * m + 1)) (tt (2 * m)) (tt (2 * m) m)
      (fun i hi => tt_ge_mid (by simp at hi; omega))
    simpa using this
  have htm : tt (2 * m) m = SU2.dco 1 (2 * m) (2 * m) ^ 2 * SU2.Nk (2 * m) (2 * m) := rfl
  have hGpos : 0 < SU2.Gram 1 1 (2 * m) := by linarith [Gram_ge_one 1 (2 * m)]
  rw [← htm, div_le_iff₀ hGpos]
  have h0 := tt_nonneg (j := 2 * m) (i := m) (by omega)
  have : (9 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast; have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  nlinarith

lemma q_odd {j : ℕ} (hj : Odd j) : qS 1 j = 0 := by
  obtain ⟨i, rfl⟩ := hj
  rw [qS_simp, SU2.dco_odd]; simp

lemma q_four : qS 1 4 = 9 / 64 := by
  norm_num [qS, SU2.dco, SU2.Gram, SU2.Nk, SU2.kap, Finset.sum_range_succ, Finset.prod_range_succ]

lemma q_six : qS 1 6 = 25 / 256 := by
  norm_num [qS, SU2.dco, SU2.Gram, SU2.Nk, SU2.kap, Finset.sum_range_succ, Finset.prod_range_succ]

lemma q_bound {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≠ 2) : qS 1 j ≤ 9 / 64 := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ho
  · rw [← two_mul]
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | hm
    · rw [show 2 * 2 = 4 from rfl, q_four]
    · rw [show 2 * 3 = 6 from rfl, q_six]; norm_num
    · linarith [q_large hm]
  · rw [q_odd ho]; norm_num

lemma q_nonneg (j : ℕ) : 0 ≤ qS 1 j := by
  rw [qS_simp]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (kap_pos j).le) (by linarith [Gram_ge_one 1 j])

lemma ip_re_conj (x y : Vc d) : (star y ⬝ᵥ x).re = (star x ⬝ᵥ y).re := by
  rw [star_dotProduct, Complex.star_def, Complex.conj_re]

lemma pair_bound {E : Mt d} (hE : E * E = E) (hEh : E.IsHermitian) {x y : Vc d}
    (hy : E *ᵥ y = y) (hq : (star x ⬝ᵥ (E *ᵥ x)).re ≤ 9 / 64 * (star x ⬝ᵥ x).re) :
    (star x ⬝ᵥ y).re ≤ 3 / 16 * ((star x ⬝ᵥ x).re + (star y ⬝ᵥ y).re) := by
  set z := E *ᵥ x with hz
  have hxy : star x ⬝ᵥ y = star z ⬝ᵥ y := by
    calc star x ⬝ᵥ y = star x ⬝ᵥ (E *ᵥ y) := by rw [hy]
      _ = star z ⬝ᵥ y := ip_herm hEh x y
  have hzz : star z ⬝ᵥ z = star x ⬝ᵥ (E *ᵥ x) := by
    calc star z ⬝ᵥ z = star x ⬝ᵥ (E *ᵥ z) := (ip_herm hEh x z).symm
      _ = star x ⬝ᵥ (E *ᵥ x) := by rw [hz, mulVec_mulVec, hE]
  set c : ℂ := ((8 / 3 : ℝ) : ℂ)
  have hc : star c = c := Complex.conj_ofReal _
  have hw := ip_self_nonneg (c • z - y)
  have e : star (c • z - y) ⬝ᵥ (c • z - y) =
      c * (c * (star z ⬝ᵥ z)) - c * (star z ⬝ᵥ y) - c * (star y ⬝ᵥ z) + star y ⬝ᵥ y := by
    rw [star_sub, star_smul, hc, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]; ring
  rw [e] at hw
  simp only [Complex.add_re, Complex.sub_re, c, Complex.re_ofReal_mul] at hw
  rw [ip_re_conj z y, hzz] at hw
  rw [hxy]
  nlinarith

lemma ip_E_self {E : Mt d} (hE : E * E = E) (hEh : E.IsHermitian) (ψ : Vc d) :
    star ψ ⬝ᵥ (E *ᵥ ψ) = star (E *ᵥ ψ) ⬝ᵥ (E *ᵥ ψ) := by
  calc star ψ ⬝ᵥ (E *ᵥ ψ) = star ψ ⬝ᵥ (E *ᵥ (E *ᵥ ψ)) := by rw [mulVec_mulVec, hE]
    _ = _ := ip_herm hEh ψ _

lemma gersh {E1 E2 E3 : Mt d} (i1 : E1 * E1 = E1) (h1 : E1.IsHermitian) (i2 : E2 * E2 = E2)
    (h2 : E2.IsHermitian) (i3 : E3 * E3 = E3) (h3 : E3.IsHermitian) {ψ : Vc d} {μ : ℝ}
    (hψ : (E1 + E2 + E3) *ᵥ ψ = (μ : ℂ) • ψ) (hψ0 : ψ ≠ 0)
    (q12 : (star (E1 *ᵥ ψ) ⬝ᵥ (E2 *ᵥ (E1 *ᵥ ψ))).re ≤ 9 / 64 * (star (E1 *ᵥ ψ) ⬝ᵥ (E1 *ᵥ ψ)).re)
    (q13 : (star (E1 *ᵥ ψ) ⬝ᵥ (E3 *ᵥ (E1 *ᵥ ψ))).re ≤ 9 / 64 * (star (E1 *ᵥ ψ) ⬝ᵥ (E1 *ᵥ ψ)).re)
    (q21 : (star (E2 *ᵥ ψ) ⬝ᵥ (E1 *ᵥ (E2 *ᵥ ψ))).re ≤ 9 / 64 * (star (E2 *ᵥ ψ) ⬝ᵥ (E2 *ᵥ ψ)).re)
    (q23 : (star (E2 *ᵥ ψ) ⬝ᵥ (E3 *ᵥ (E2 *ᵥ ψ))).re ≤ 9 / 64 * (star (E2 *ᵥ ψ) ⬝ᵥ (E2 *ᵥ ψ)).re)
    (q31 : (star (E3 *ᵥ ψ) ⬝ᵥ (E1 *ᵥ (E3 *ᵥ ψ))).re ≤ 9 / 64 * (star (E3 *ᵥ ψ) ⬝ᵥ (E3 *ᵥ ψ)).re)
    (q32 : (star (E3 *ᵥ ψ) ⬝ᵥ (E2 *ᵥ (E3 *ᵥ ψ))).re ≤ 9 / 64 * (star (E3 *ᵥ ψ) ⬝ᵥ (E3 *ᵥ ψ)).re) :
    μ ≤ 7 / 4 := by
  have f1 : E1 *ᵥ (E1 *ᵥ ψ) = E1 *ᵥ ψ := by rw [mulVec_mulVec, i1]
  have f2 : E2 *ᵥ (E2 *ᵥ ψ) = E2 *ᵥ ψ := by rw [mulVec_mulVec, i2]
  have f3 : E3 *ᵥ (E3 *ᵥ ψ) = E3 *ᵥ ψ := by rw [mulVec_mulVec, i3]
  have p12 := pair_bound i2 h2 f2 q12
  have p13 := pair_bound i3 h3 f3 q13
  have p21 := pair_bound i1 h1 f1 q21
  have p23 := pair_bound i3 h3 f3 q23
  have p31 := pair_bound i1 h1 f1 q31
  have p32 := pair_bound i2 h2 f2 q32
  set x1 := E1 *ᵥ ψ
  set x2 := E2 *ᵥ ψ
  set x3 := E3 *ᵥ ψ
  have hM : (E1 + E2 + E3) *ᵥ ψ = x1 + x2 + x3 := by simp only [add_mulVec, x1, x2, x3]
  have hT : star ψ ⬝ᵥ ((E1 + E2 + E3) *ᵥ ψ) =
      star x1 ⬝ᵥ x1 + star x2 ⬝ᵥ x2 + star x3 ⬝ᵥ x3 := by
    rw [hM, dotProduct_add, dotProduct_add, ip_E_self i1 h1, ip_E_self i2 h2, ip_E_self i3 h3]
  rw [hψ, ip_smul_right] at hT
  have hS : star ((E1 + E2 + E3) *ᵥ ψ) ⬝ᵥ ((E1 + E2 + E3) *ᵥ ψ) =
      star x1 ⬝ᵥ x1 + star x2 ⬝ᵥ x2 + star x3 ⬝ᵥ x3 +
      (star x1 ⬝ᵥ x2 + star x1 ⬝ᵥ x3 + star x2 ⬝ᵥ x1 + star x2 ⬝ᵥ x3 +
        star x3 ⬝ᵥ x1 + star x3 ⬝ᵥ x2) := by
    rw [hM]; simp only [star_add, add_dotProduct, dotProduct_add]; ring
  rw [hψ, ip_smul_left, ip_smul_right, Complex.star_def, Complex.conj_ofReal] at hS
  have hTr := congrArg Complex.re hT
  have hSr := congrArg Complex.re hS
  simp only [Complex.add_re, Complex.re_ofReal_mul] at hTr hSr
  have hn := ip_self_pos hψ0
  have n1 := ip_self_nonneg x1
  have n2 := ip_self_nonneg x2
  have n3 := ip_self_nonneg x3
  have key : μ * (μ * (star ψ ⬝ᵥ ψ).re) ≤ 7 / 4 * (μ * (star ψ ⬝ᵥ ψ).re) := by
    rw [hSr, hTr]; linarith
  by_contra hc; push_neg at hc
  have : 7 / 4 * (μ * (star ψ ⬝ᵥ ψ).re) < μ * (μ * (star ψ ⬝ᵥ ψ).re) := by
    have : 0 < μ * (star ψ ⬝ᵥ ψ).re := mul_pos (by linarith) hn
    nlinarith
  linarith

lemma cubic {E1 E2 E3 : Mt d} {K1 K2 K3 V : Vc d → Prop} {x1 x2 x3 : Vc d} {ν q s : ℂ}
    (e1 : ν • x1 = E1 *ᵥ x2 + E1 *ᵥ x3) (e2 : ν • x2 = E2 *ᵥ x1 + E2 *ᵥ x3)
    (e3 : ν • x3 = E3 *ᵥ x1 + E3 *ᵥ x2)
    (k1 : K1 x1) (k2 : K2 x2) (k3 : K3 x3) (v1 : V x1) (v2 : V x2)
    (m3 : ∀ y, V y → K3 (E3 *ᵥ y))
    (P12 : ∀ y, K1 y → E1 *ᵥ (E2 *ᵥ y) = q • y) (P21 : ∀ y, K2 y → E2 *ᵥ (E1 *ᵥ y) = q • y)
    (P31 : ∀ y, K3 y → E3 *ᵥ (E1 *ᵥ y) = q • y) (P32 : ∀ y, K3 y → E3 *ᵥ (E2 *ᵥ y) = q • y)
    (T3 : ∀ y, K3 y → E3 *ᵥ (E1 *ᵥ (E2 *ᵥ y)) + E3 *ᵥ (E2 *ᵥ (E1 *ᵥ y)) = s • y) :
    (ν ^ 3 - 3 * q * ν - s) • x3 = 0 := by
  have s2 : ν • (E3 *ᵥ x1) = E3 *ᵥ (E1 *ᵥ x2) + E3 *ᵥ (E1 *ᵥ x3) := by
    rw [← mulVec_smul, e1, mulVec_add]
  have s3 : ν • (E3 *ᵥ x2) = E3 *ᵥ (E2 *ᵥ x1) + E3 *ᵥ (E2 *ᵥ x3) := by
    rw [← mulVec_smul, e2, mulVec_add]
  have s4 : ν • (E3 *ᵥ (E1 *ᵥ x2)) = q • (E3 *ᵥ x1) + E3 *ᵥ (E1 *ᵥ (E2 *ᵥ x3)) := by
    rw [← mulVec_smul, ← mulVec_smul, e2, mulVec_add, mulVec_add, P12 x1 k1, mulVec_smul]
  have s5 : ν • (E3 *ᵥ (E1 *ᵥ x3)) = q • (E3 *ᵥ x1) + q • (E3 *ᵥ x2) := by
    rw [← mulVec_smul, ← mulVec_smul, e3, mulVec_add, mulVec_add, P31 _ (m3 x1 v1),
      P31 _ (m3 x2 v2)]
  have s6 : ν • (E3 *ᵥ (E2 *ᵥ x1)) = q • (E3 *ᵥ x2) + E3 *ᵥ (E2 *ᵥ (E1 *ᵥ x3)) := by
    rw [← mulVec_smul, ← mulVec_smul, e1, mulVec_add, mulVec_add, P21 x2 k2, mulVec_smul]
  have s7 : ν • (E3 *ᵥ (E2 *ᵥ x3)) = q • (E3 *ᵥ x1) + q • (E3 *ᵥ x2) := by
    rw [← mulVec_smul, ← mulVec_smul, e3, mulVec_add, mulVec_add, P32 _ (m3 x1 v1),
      P32 _ (m3 x2 v2)]
  have key : ν ^ 3 • x3 = (3 * q) • (ν • x3) + s • x3 := by
    calc ν ^ 3 • x3 = ν • (ν • (ν • x3)) := by rw [smul_smul, smul_smul]; congr 1; ring
      _ = ν • (ν • (E3 *ᵥ x1) + ν • (E3 *ᵥ x2)) := by rw [e3, smul_add]
      _ = ν • (E3 *ᵥ (E1 *ᵥ x2)) + ν • (E3 *ᵥ (E1 *ᵥ x3)) +
          (ν • (E3 *ᵥ (E2 *ᵥ x1)) + ν • (E3 *ᵥ (E2 *ᵥ x3))) := by
        rw [s2, s3, smul_add, smul_add, smul_add]
      _ = (3 * q) • (E3 *ᵥ x1 + E3 *ᵥ x2) + (E3 *ᵥ (E1 *ᵥ (E2 *ᵥ x3)) +
          E3 *ᵥ (E2 *ᵥ (E1 *ᵥ x3))) := by
        rw [s4, s5, s6, s7]; module
      _ = (3 * q) • (ν • x3) + s • x3 := by rw [e3, T3 x3 k3]
  rw [sub_smul, sub_smul, key]; module

lemma ip_yv_succ_gen {S : SU2 d} {v : Vc d} {r : ℝ} (hv : S.C *ᵥ v = 0)
    (hL : S.Cas *ᵥ v = (r : ℂ) • v) (m : ℕ) :
    star ((S.Lm ^ (m + 1)) *ᵥ v) ⬝ᵥ ((S.Lm ^ (m + 1)) *ᵥ v) =
      ((r - 4 * (m : ℝ) ^ 2 - 4 * m : ℝ) : ℂ) * (star ((S.Lm ^ m) *ᵥ v) ⬝ᵥ ((S.Lm ^ m) *ᵥ v)) := by
  rw [SU2.yv_succ, SU2.ip_Lm, SU2.LpLm_vec (SU2.Cas_yv hL m) (SU2.C_yv hv m), ip_smul_right]
  congr 2; ring

lemma j_exists {S : SU2 d} {v : Vc d} (hv0 : v ≠ 0) (hv : S.C *ᵥ v = 0) {r : ℝ}
    (hL : S.Cas *ᵥ v = (r : ℂ) • v) : ∃ j : ℕ, r = SU2.Lj j := by
  set a : ℕ → ℝ := fun m => (star ((S.Lm ^ m) *ᵥ v) ⬝ᵥ ((S.Lm ^ m) *ᵥ v)).re with ha_def
  have ha : ∀ m : ℕ, a (m + 1) = (r - 4 * (m : ℝ) ^ 2 - 4 * m) * a m := by
    intro m; simp only [a]; rw [ip_yv_succ_gen hv hL m, Complex.re_ofReal_mul]
  have ha0 : ∀ m, 0 ≤ a m := fun m => ip_self_nonneg _
  have hex : ∃ m, a m = 0 := by
    refine ⟨⌈r⌉₊ + 1, ?_⟩
    by_contra hne
    have hpos : 0 < a (⌈r⌉₊ + 1) := lt_of_le_of_ne (ha0 _) (Ne.symm hne)
    have hM : r < ((⌈r⌉₊ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil r; push_cast; linarith
    have hM1 : (1 : ℝ) ≤ ((⌈r⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈r⌉₊]
    have : a (⌈r⌉₊ + 1 + 1) < 0 := by
      rw [ha]; apply mul_neg_of_neg_of_pos _ hpos; nlinarith
    linarith [ha0 (⌈r⌉₊ + 1 + 1)]
  classical
  have hM0 : a (Nat.find hex) = 0 := Nat.find_spec hex
  have hM0pos : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hM0
    simp only [a, pow_zero, one_mulVec] at hM0
    exact hv0 (ip_self_eq_zero.mp hM0)
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hjne : a j ≠ 0 := Nat.find_min hex (by omega : j < Nat.find hex)
  refine ⟨j, ?_⟩
  have h1 := ha j
  rw [← hj, hM0] at h1
  have := (mul_eq_zero.mp h1.symm).resolve_right hjne
  unfold SU2.Lj; linarith

lemma lam_real {S : SU2 d} {ψ : Vc d} (hψ0 : ψ ≠ 0) {L : ℂ} (hC : S.Cas *ᵥ ψ = L • ψ) :
    L = (L.re : ℂ) := by
  have h := ip_herm S.Cas_herm ψ ψ
  rw [hC, ip_smul_right, ip_smul_left] at h
  have hn : star ψ ⬝ᵥ ψ ≠ 0 := fun h0 => hψ0 (dotProduct_star_self_eq_zero.mp h0)
  have : L = star L := mul_right_cancel₀ hn h
  exact (Complex.conj_eq_iff_re.mp this.symm).symm

lemma cas_zero {S : SU2 d} {ψ : Vc d} (h : S.Cas *ᵥ ψ = 0) :
    S.A *ᵥ ψ = 0 ∧ S.B *ᵥ ψ = 0 ∧ S.C *ᵥ ψ = 0 := by
  have e : star ψ ⬝ᵥ (S.Cas *ᵥ ψ) = star (S.A *ᵥ ψ) ⬝ᵥ (S.A *ᵥ ψ) +
      star (S.B *ᵥ ψ) ⬝ᵥ (S.B *ᵥ ψ) + star (S.C *ᵥ ψ) ⬝ᵥ (S.C *ᵥ ψ) := by
    simp only [SU2.Cas, add_mulVec, dotProduct_add, ← mulVec_mulVec]
    rw [ip_herm S.hA ψ, ip_herm S.hB ψ, ip_herm S.hC ψ]
  rw [h, dotProduct_zero] at e
  have hr := congrArg Complex.re e
  simp only [Complex.add_re, Complex.zero_re] at hr
  have n1 := ip_self_nonneg (S.A *ᵥ ψ)
  have n2 := ip_self_nonneg (S.B *ᵥ ψ)
  have n3 := ip_self_nonneg (S.C *ᵥ ψ)
  exact ⟨ip_self_eq_zero.mp (by linarith), ip_self_eq_zero.mp (by linarith),
    ip_self_eq_zero.mp (by linarith)⟩

lemma qform {E F X : Mt d} (hE : IsProj E X) {x : Vc d} (hx : X *ᵥ x = 0) {q : ℝ}
    (hP : E *ᵥ (F *ᵥ x) = (q : ℂ) • x) (hq : q ≤ 9 / 64) :
    (star x ⬝ᵥ (F *ᵥ x)).re ≤ 9 / 64 * (star x ⬝ᵥ x).re := by
  have : star x ⬝ᵥ (F *ᵥ x) = (q : ℂ) * (star x ⬝ᵥ x) := by
    calc star x ⬝ᵥ (F *ᵥ x) = star (E *ᵥ x) ⬝ᵥ (F *ᵥ x) := by rw [hE.E_of_ker hx]
      _ = star x ⬝ᵥ (E *ᵥ (F *ᵥ x)) := (hE.ip_E x _).symm
      _ = _ := by rw [hP, ip_smul_right]
  rw [this, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_right hq (ip_self_nonneg x)

lemma eqn {E : Mt d} (hE : E * E = E) {ψ x1 x2 x3 y : Vc d} {μ : ℝ} (hy : y = (μ : ℂ) • ψ)
    (hsum : y = x1 + x2 + x3) (hx1 : x1 = E *ᵥ ψ) :
    ((μ - 1 : ℝ) : ℂ) • x1 = E *ᵥ x2 + E *ᵥ x3 := by
  have h1 : E *ᵥ y = (μ : ℂ) • x1 := by rw [hy, mulVec_smul, hx1]
  have h2 : E *ᵥ x1 = x1 := by rw [hx1, mulVec_mulVec, hE]
  rw [hsum, mulVec_add, mulVec_add, h2] at h1
  push_cast; rw [sub_smul, one_smul, ← h1]; abel

namespace Data

variable (D : Data d)

lemma Emul {E E' : Mt d} (hE : D.U * E * star D.U = E') (y : Vc d) :
    E' *ᵥ y = D.U *ᵥ (E *ᵥ (star D.U *ᵥ y)) := by
  rw [← hE, ← mulVec_mulVec, ← mulVec_mulVec]

lemma UstarU (y : Vc d) : star D.U *ᵥ (D.U *ᵥ y) = y := by
  rw [mulVec_mulVec, D.hU1, one_mulVec]

lemma transfer2 {E F E' F' X X' : Mt d} (hE : D.U * E * star D.U = E')
    (hF : D.U * F * star D.U = F') (hX : D.U * X * star D.U = X') {L q : ℂ}
    (h : ∀ y, D.InK X L y → E *ᵥ (F *ᵥ y) = q • y) :
    ∀ y, D.InK X' L y → E' *ᵥ (F' *ᵥ y) = q • y := by
  intro y hy
  rw [D.Emul hF, D.Emul hE, D.UstarU, h _ (D.Ustar_maps hX hy), mulVec_smul, D.UUstar]

lemma transfer3 {E F G E' F' G' X X' : Mt d} (hE : D.U * E * star D.U = E')
    (hF : D.U * F * star D.U = F') (hG : D.U * G * star D.U = G')
    (hX : D.U * X * star D.U = X') {L s : ℂ}
    (h : ∀ y, D.InK X L y → E *ᵥ (F *ᵥ (G *ᵥ y)) + E *ᵥ (G *ᵥ (F *ᵥ y)) = s • y) :
    ∀ y, D.InK X' L y → E' *ᵥ (F' *ᵥ (G' *ᵥ y)) + E' *ᵥ (G' *ᵥ (F' *ᵥ y)) = s • y := by
  intro y hy
  simp only [D.Emul hE, D.Emul hF, D.Emul hG, D.UstarU]
  rw [← mulVec_add, h _ (D.Ustar_maps hX hy), mulVec_smul, D.UUstar]

theorem per_eig {ψ : Vc d} (hψ0 : ψ ≠ 0) {μ : ℝ}
    (hM : (D.EA + D.EB + D.EC) *ᵥ ψ = (μ : ℂ) • ψ) {L : ℂ} (hC : D.S.Cas *ᵥ ψ = L • ψ) :
    μ ≤ 7 / 4 ∨ μ = 3 := by
  have kA := D.E_mapsK D.pA D.EA_Cas hC
  have kB := D.E_mapsK D.pB D.EB_Cas hC
  have kC := D.E_mapsK D.pC D.EC_Cas hC
  have hMsum : (D.EA + D.EB + D.EC) *ᵥ ψ = D.EA *ᵥ ψ + D.EB *ᵥ ψ + D.EC *ᵥ ψ := by
    simp only [add_mulVec]
  by_cases hK : ∃ v, D.InK D.S.C L v ∧ v ≠ 0
  · obtain ⟨v, hv, hv0⟩ := hK
    have hLr := lam_real hψ0 hC
    obtain ⟨j, hj⟩ := j_exists hv0 hv.1 (by rw [← hLr]; exact hv.2)
    have hLj : L = ((SU2.Lj j : ℝ) : ℂ) := by rw [hLr, hj]
    subst hLj
    have PCA : ∀ y, D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) y →
        D.EC *ᵥ (D.EA *ᵥ y) = ((qS 1 j : ℝ) : ℂ) • y := fun y hy => D.ECEA hy
    have PCB : ∀ y, D.InK D.S.C ((SU2.Lj j : ℝ) : ℂ) y →
        D.EC *ᵥ (D.EB *ᵥ y) = ((qS 1 j : ℝ) : ℂ) • y := fun y hy => D.ECEB hy
    have PAB := D.transfer2 D.UEC D.UEA D.hUC PCA
    have PAC := D.transfer2 D.UEC D.UEB D.hUC PCB
    have PBC := D.transfer2 D.UEA D.UEB D.hUA PAB
    have PBA := D.transfer2 D.UEA D.UEC D.hUA PAC
    rcases (show j = 0 ∨ j = 2 ∨ (1 ≤ j ∧ j ≠ 2) by omega) with rfl | rfl | ⟨hj1, hj2⟩
    · right
      have h0 : D.S.Cas *ᵥ ψ = 0 := by rw [hC]; simp [SU2.Lj]
      obtain ⟨hA0, hB0, hC0⟩ := cas_zero h0
      rw [hMsum, D.pA.E_of_ker hA0, D.pB.E_of_ker hB0, D.pC.E_of_ker hC0] at hM
      have : ((μ : ℂ) - 3) • ψ = 0 := by rw [sub_smul, ← hM]; module
      rcases smul_eq_zero.mp this with h | h
      · have : (μ : ℂ) = 3 := sub_eq_zero.mp h
        exact_mod_cast this
      · exact absurd h hψ0
    · left
      have TC : ∀ y, D.InK D.S.C ((SU2.Lj 2 : ℝ) : ℂ) y →
          D.EC *ᵥ (D.EA *ᵥ (D.EB *ᵥ y)) + D.EC *ᵥ (D.EB *ᵥ (D.EA *ᵥ y)) =
            ((trS 2 : ℝ) : ℂ) • y := fun y hy => D.triple hy
      have TA := D.transfer3 D.UEC D.UEA D.UEB D.hUC TC
      have TB := D.transfer3 D.UEA D.UEB D.UEC D.hUA TA
      have mA : ∀ y, D.S.Cas *ᵥ y = ((SU2.Lj 2 : ℝ) : ℂ) • y →
          D.InK D.S.A ((SU2.Lj 2 : ℝ) : ℂ) (D.EA *ᵥ y) := fun y hy => D.E_mapsK D.pA D.EA_Cas hy
      have mB : ∀ y, D.S.Cas *ᵥ y = ((SU2.Lj 2 : ℝ) : ℂ) • y →
          D.InK D.S.B ((SU2.Lj 2 : ℝ) : ℂ) (D.EB *ᵥ y) := fun y hy => D.E_mapsK D.pB D.EB_Cas hy
      have mC : ∀ y, D.S.Cas *ᵥ y = ((SU2.Lj 2 : ℝ) : ℂ) • y →
          D.InK D.S.C ((SU2.Lj 2 : ℝ) : ℂ) (D.EC *ᵥ y) := fun y hy => D.E_mapsK D.pC D.EC_Cas hy
      have eA := eqn D.pA.idem hM (by rw [hMsum]) rfl
      have eB := eqn D.pB.idem hM (by rw [hMsum]; abel : _ = D.EB *ᵥ ψ + D.EA *ᵥ ψ + D.EC *ᵥ ψ) rfl
      have eC := eqn D.pC.idem hM (by rw [hMsum]; abel : _ = D.EC *ᵥ ψ + D.EA *ᵥ ψ + D.EB *ᵥ ψ) rfl
      have eB' : ((μ - 1 : ℝ) : ℂ) • (D.EB *ᵥ ψ) = D.EB *ᵥ (D.EC *ᵥ ψ) + D.EB *ᵥ (D.EA *ᵥ ψ) := by
        rw [eB]; abel
      have eC' : ((μ - 1 : ℝ) : ℂ) • (D.EC *ᵥ ψ) = D.EC *ᵥ (D.EB *ᵥ ψ) + D.EC *ᵥ (D.EA *ᵥ ψ) := by
        rw [eC]; abel
      have eA' : ((μ - 1 : ℝ) : ℂ) • (D.EA *ᵥ ψ) = D.EA *ᵥ (D.EC *ᵥ ψ) + D.EA *ᵥ (D.EB *ᵥ ψ) := by
        rw [eA]; abel

      have cC := cubic eA eB eC kA kB kC kA.2 kB.2 mC PAB PBA PCA PCB TC

      have cA := cubic eB' eC' eA kB kC kA kB.2 kC.2 mA PBC PCB PAB PAC TA

      have cB := cubic eC eA' eB' kC kA kB kC.2 kA.2 mB PCA PAC PBC PBA TB
      rw [q_two, tr_two] at cC cA cB
      by_cases hall : D.EA *ᵥ ψ = 0 ∧ D.EB *ᵥ ψ = 0 ∧ D.EC *ᵥ ψ = 0
      · obtain ⟨h1, h2, h3⟩ := hall
        rw [hMsum, h1, h2, h3] at hM
        have : (μ : ℂ) • ψ = 0 := by rw [← hM]; simp
        rcases smul_eq_zero.mp this with h | h
        · have : μ = 0 := by exact_mod_cast h
          linarith
        · exact absurd h hψ0
      · have hc : (((μ - 1 : ℝ) : ℂ) ^ 3 - 3 * ((1 / 4 : ℝ) : ℂ) * ((μ - 1 : ℝ) : ℂ) -
            ((-1 / 4 : ℝ) : ℂ)) = 0 := by
          by_cases h1 : D.EA *ᵥ ψ = 0
          · by_cases h2 : D.EB *ᵥ ψ = 0
            · have h3 : D.EC *ᵥ ψ ≠ 0 := fun h3 => hall ⟨h1, h2, h3⟩
              exact (smul_eq_zero.mp cC).resolve_right h3
            · exact (smul_eq_zero.mp cB).resolve_right h2
          · exact (smul_eq_zero.mp cA).resolve_right h1
        have hr : (μ - 1) ^ 3 - 3 * (1 / 4) * (μ - 1) - (-1 / 4) = (0 : ℝ) := by
          exact_mod_cast hc
        have hfac : (μ - 1 - 1 / 2) ^ 2 * (μ - 1 + 1) = 0 := by linear_combination hr
        rcases mul_eq_zero.mp hfac with h | h
        · have : μ - 1 - 1 / 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
          linarith
        · linarith
    · left
      have hq := q_bound hj1 hj2
      exact gersh D.pA.idem D.pA.herm D.pB.idem D.pB.herm D.pC.idem D.pC.herm hM hψ0
        (qform D.pA kA.1 (PAB _ kA) hq) (qform D.pA kA.1 (PAC _ kA) hq)
        (qform D.pB kB.1 (PBA _ kB) hq) (qform D.pB kB.1 (PBC _ kB) hq)
        (qform D.pC kC.1 (PCA _ kC) hq) (qform D.pC kC.1 (PCB _ kC) hq)
  · push_neg at hK
    left
    have hxC : D.EC *ᵥ ψ = 0 := hK _ kC
    have hxB : D.EB *ᵥ ψ = 0 := D.U_kill (hK _ (D.U_mapsB kB))
    have hxA : D.EA *ᵥ ψ = 0 := D.U_kill (D.U_kill (hK _ (D.U_mapsB (D.U_mapsA kA))))
    rw [hMsum, hxA, hxB, hxC] at hM
    have : (μ : ℂ) • ψ = 0 := by rw [← hM]; simp
    rcases smul_eq_zero.mp this with h | h
    · have : μ = 0 := by exact_mod_cast h
      linarith
    · exact absurd h hψ0

end Data

lemma simul {M T : Mt d} (hMT : M * T = T * M) {μ : ℂ} {x : Vc d} (hx : x ≠ 0)
    (hMx : M *ᵥ x = μ • x) : ∃ y : Vc d, y ≠ 0 ∧ ∃ L : ℂ, M *ᵥ y = μ • y ∧ T *ᵥ y = L • y := by
  let W : Submodule ℂ (Vc d) := LinearMap.ker (Matrix.mulVecLin (M - μ • (1 : Mt d)))
  have memW : ∀ y, y ∈ W ↔ M *ᵥ y = μ • y := by
    intro y
    simp only [W, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
      sub_eq_zero]
  have hinv : ∀ y ∈ W, Matrix.mulVecLin T y ∈ W := by
    intro y hy
    rw [memW] at hy ⊢
    rw [Matrix.mulVecLin_apply, mulVec_mulVec, hMT, ← mulVec_mulVec, hy, mulVec_smul]
  let g : Module.End ℂ W := (Matrix.mulVecLin T).restrict hinv
  have : Nontrivial W := ⟨⟨⟨x, (memW x).mpr hMx⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue g
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  refine ⟨w, fun h => hw.2 (Subtype.ext h), c, (memW w).mp w.2, ?_⟩
  have := congrArg Subtype.val hw.apply_eq_smul
  simpa [g, LinearMap.restrict_apply, Matrix.mulVecLin_apply] using this

theorem main_thm {d : ℕ} (A B C U EA EB EC : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hAB : A * B - B * A = (2 * Complex.I) • C) (hBC : B * C - C * B = (2 * Complex.I) • A)
    (hCA : C * A - A * C = (2 * Complex.I) • B)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUA : U * A * star U = B) (hUB : U * B * star U = C) (hUC : U * C * star U = A)
    (hEA : EA * EA = EA ∧ EA.IsHermitian ∧ ∀ v, Matrix.mulVec EA v = v ↔ Matrix.mulVec A v = 0)
    (hEB : EB * EB = EB ∧ EB.IsHermitian ∧ ∀ v, Matrix.mulVec EB v = v ↔ Matrix.mulVec B v = 0)
    (hEC : EC * EC = EC ∧ EC.IsHermitian ∧ ∀ v, Matrix.mulVec EC v = v ↔ Matrix.mulVec C v = 0) :
    ((3 - (EA + EB + EC)) ^ 2 - ((5 / 4 : ℝ) : ℂ) • (3 - (EA + EB + EC))).PosSemidef := by
  let S : SU2 d := ⟨A, B, C, hA, hB, hC, hAB, hBC, hCA⟩
  let D : Data d := ⟨S, U, EA, EB, EC, mem_unitaryGroup_iff'.mp hU, mem_unitaryGroup_iff.mp hU,
    hUA, hUB, hUC, ⟨hEA.1, hEA.2.1, hEA.2.2⟩, ⟨hEB.1, hEB.2.1, hEB.2.2⟩, ⟨hEC.1, hEC.2.1, hEC.2.2⟩⟩
  change ((3 - (D.EA + D.EB + D.EC)) ^ 2 - ((5 / 4 : ℝ) : ℂ) • (3 - (D.EA + D.EB + D.EC))).PosSemidef
  have hMC : (D.EA + D.EB + D.EC) * D.S.Cas = D.S.Cas * (D.EA + D.EB + D.EC) := by
    simp only [add_mul, mul_add, D.EA_Cas, D.EB_Cas, D.EC_Cas]
  have key : ∀ (x : Vc d) (μ : ℝ), x ≠ 0 → (D.EA + D.EB + D.EC) *ᵥ x = (μ : ℂ) • x →
      μ ≤ 7 / 4 ∨ μ = 3 := by
    intro x μ hx hMx
    obtain ⟨y, hy0, L, hMy, hCy⟩ := simul hMC hx hMx
    exact D.per_eig hy0 hMy hCy
  have hMh : (D.EA + D.EB + D.EC).IsHermitian := (D.pA.herm.add D.pB.herm).add D.pC.herm
  have hN : (3 - (D.EA + D.EB + D.EC)).IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_sub, conjTranspose_ofNat, hMh.eq]
  set N := 3 - (D.EA + D.EB + D.EC) with hNdef
  have h3 : ∀ v : Vc d, (3 : Mt d) *ᵥ v = (3 : ℂ) • v := by
    intro v
    rw [show (3 : Mt d) = ((3 : ℕ) : Mt d) by norm_num, natCast_mulVec]; norm_num
  have hev : ∀ i, 0 ≤ hN.eigenvalues i ^ 2 - 5 / 4 * hN.eigenvalues i := by
    intro i
    set b := hN.eigenvectorBasis i
    have hb := hN.mulVec_eigenvectorBasis i
    have hb0 : (⇑b : Vc d) ≠ 0 := by
      intro h
      apply hN.eigenvectorBasis.orthonormal.ne_zero i
      ext k; simpa using congrFun h k
    have hMb : (D.EA + D.EB + D.EC) *ᵥ ⇑b = ((3 - hN.eigenvalues i : ℝ) : ℂ) • ⇑b := by
      have e : (D.EA + D.EB + D.EC) = 3 - N := by rw [hNdef]; abel
      rw [e, sub_mulVec, h3, hb, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      push_cast; rw [sub_smul]; rfl
    rcases key _ _ hb0 hMb with h | h <;> nlinarith
  have hspec := hN.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set W : Mt d := (hN.eigenvectorUnitary : Mt d)
  have hWW : star W * W = 1 := mem_unitaryGroup_iff'.mp hN.eigenvectorUnitary.2
  set Dg : Mt d := diagonal (RCLike.ofReal ∘ hN.eigenvalues)
  have e1 : N ^ 2 - ((5 / 4 : ℝ) : ℂ) • N = W * (Dg * Dg - ((5 / 4 : ℝ) : ℂ) • Dg) * star W := by
    rw [hspec, sq]
    calc W * Dg * star W * (W * Dg * star W) - ((5 / 4 : ℝ) : ℂ) • (W * Dg * star W) =
        W * Dg * (star W * W) * Dg * star W - ((5 / 4 : ℝ) : ℂ) • (W * Dg * star W) := by
          simp only [mul_assoc]
      _ = W * (Dg * Dg - ((5 / 4 : ℝ) : ℂ) • Dg) * star W := by
          rw [hWW, mul_one]
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have e2 : Dg * Dg - ((5 / 4 : ℝ) : ℂ) • Dg =
      diagonal (fun i => ((hN.eigenvalues i ^ 2 - 5 / 4 * hN.eigenvalues i : ℝ) : ℂ)) := by
    simp only [Dg, diagonal_mul_diagonal]
    ext i k
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, Function.comp_apply, smul_eq_mul,
      RCLike.ofReal_eq_complex_ofReal]
    split_ifs <;> push_cast <;> ring
  rw [e1, e2]
  have hD : (diagonal (fun i => ((hN.eigenvalues i ^ 2 - 5 / 4 * hN.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (hev i)
  have := hD.mul_mul_conjTranspose_same W
  rwa [← star_eq_conjTranspose] at this

end SU2B

open scoped ComplexOrder

theorem solution {d : ℕ} (A B C U EA EB EC : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (hAB : A * B - B * A = (2 * Complex.I) • C) (hBC : B * C - C * B = (2 * Complex.I) • A)
    (hCA : C * A - A * C = (2 * Complex.I) • B)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hUA : U * A * star U = B) (hUB : U * B * star U = C) (hUC : U * C * star U = A)
    (hEA : EA * EA = EA ∧ EA.IsHermitian ∧ ∀ v, Matrix.mulVec EA v = v ↔ Matrix.mulVec A v = 0)
    (hEB : EB * EB = EB ∧ EB.IsHermitian ∧ ∀ v, Matrix.mulVec EB v = v ↔ Matrix.mulVec B v = 0)
    (hEC : EC * EC = EC ∧ EC.IsHermitian ∧ ∀ v, Matrix.mulVec EC v = v ↔ Matrix.mulVec C v = 0) :
    ((3 - (EA + EB + EC)) ^ 2 - ((5 / 4 : ℝ) : ℂ) • (3 - (EA + EB + EC))).PosSemidef :=
  SU2B.main_thm A B C U EA EB EC hA hB hC hAB hBC hCA hU hUA hUB hUC hEA hEB hEC
