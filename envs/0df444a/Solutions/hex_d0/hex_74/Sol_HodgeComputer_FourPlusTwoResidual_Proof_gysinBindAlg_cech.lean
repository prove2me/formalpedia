-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cech
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:21:06.522956+00:00
-- url     : https://prove2.me/submissions/ca8caa19-b574-40e0-9092-97ffac3dbc8e

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core
import Theorems.hex_0d.hex_e8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_alt4
import Theorems.hex_bc.hex_f1.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_cov_mul

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

private lemma alt4_of_lt {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    alt4 F i j k l = F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_of_lt F hij hjk hkl

private lemma alt4_swap01 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F j i k l = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap01 F i j k l

private lemma alt4_swap12 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i k j l = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap12 F i j k l

private lemma alt4_swap23 {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    alt4 F i j l k = -alt4 F i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_swap23 F i j k l

private lemma alt4_eq_zero_of_eq {n : ℕ} {M : Type u} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) {i j k l : Fin n}
    (h : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) :
    alt4 F i j k l = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_eq_zero_of_eq F h

private lemma alt4_map {n : ℕ} {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (φ : M →+ N) (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) :
    φ (alt4 F i j k l) = alt4 (fun a b c d => φ (F a b c d)) i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, v}.alt4_map φ F i j k l

private lemma alt3_cech_eq_alt4 {M : Type u} [AddCommGroup M]
    (α : Fin 5 → Fin 5 → Fin 5 → M) (β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M)
    (hα01 : ∀ i j k, α i j k = -α j i k)
    (hα12 : ∀ i j k, α i j k = -α i k j)
    (hαd01 : ∀ i k, α i i k = 0)
    (hβ01 : ∀ i j k l, β j i k l = -β i j k l)
    (hβ12 : ∀ i j k l, β i k j l = -β i j k l)
    (hβ23 : ∀ i j k l, β i j l k = -β i j k l)
    (hβeq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → β i j k l = 0)
    (P : Fin 5 → Prop)
    (h0123 : P 0 → P 1 → P 2 → P 3 → α 1 2 3 - α 0 2 3 + α 0 1 3 - α 0 1 2 = β 0 1 2 3)
    (h0124 : P 0 → P 1 → P 2 → P 4 → α 1 2 4 - α 0 2 4 + α 0 1 4 - α 0 1 2 = β 0 1 2 4)
    (h0134 : P 0 → P 1 → P 3 → P 4 → α 1 3 4 - α 0 3 4 + α 0 1 4 - α 0 1 3 = β 0 1 3 4)
    (h1234 : P 1 → P 2 → P 3 → P 4 → α 2 3 4 - α 1 3 4 + α 1 2 4 - α 1 2 3 = β 1 2 3 4)
    (h0234 : P 0 → P 2 → P 3 → P 4 → α 2 3 4 - α 0 3 4 + α 0 2 4 - α 0 2 3 = β 0 2 3 4)
    {i j k l : Fin 5} (hi : P i) (hj : P j) (hk : P k) (hl : P l) :
    α j k l - α i k l + α i j l - α i j k = β i j k l :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt3_cech_eq_alt4
    α β hα01 hα12 hαd01 hβ01 hβ12 hβ23 hβeq P h0123 h0124 h0134 h1234 h0234 hi hj hk hl

private lemma alt4_cech_eq_zero_fin6 {M : Type u} [AddCommGroup M]
    (C : Fin 6 → Fin 6 → Fin 6 → Fin 6 → M)
    (h01 : ∀ i j k l, C j i k l = -C i j k l)
    (h12 : ∀ i j k l, C i k j l = -C i j k l)
    (h23 : ∀ i j k l, C i j l k = -C i j k l)
    (heq : ∀ i j k l, (i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) → C i j k l = 0)
    (P : Fin 6 → Prop)
    (hord : ∀ a b c d e : Fin 6, a < b → b < c → c < d → d < e →
      P a → P b → P c → P d → P e →
      C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0)
    {a b c d e : Fin 6} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) :
    C b c d e - C a c d e + C a b d e - C a b c e + C a b c d = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_alt4.{u, u}.alt4_cech_eq_zero_fin6
    C h01 h12 h23 heq P hord ha hb hc hd he

private lemma cGysinA_swap01 {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz j i k s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_swap01 f ft fz i j k s

private lemma cGysinA_swap12 {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz i k j s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_swap12 f ft fz i j k s

private lemma cGysinA_diag01 {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i k s : Fin 5) :
    cGysinA (K := K) f ft fz i i k s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_diag01 f ft fz i k s

section CechProof

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

private lemma clear_unit {a u : A} (hu : IsUnit u) (h : u * a = 0) : a = 0 := by
  calc a = (hu.unit⁻¹.1 * u) * a := by rw [isUnit_inv_mul hu, one_mul]
    _ = hu.unit⁻¹.1 * (u * a) := by ring
    _ = 0 := by rw [h, mul_zero]

omit [CharZero K] in
private lemma cech_cA_0123 {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (s : Fin 5) :
    rawCA123 (K := K) f ft fz u1 u2 u3 s - rawCA023 (K := K) f ft fz u0 u2 u3 s +
      rawCA013 (K := K) f ft fz u0 u1 u3 s = 0 := by
  unfold rawCA123 rawCA023 rawCA013
  set W := wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s
  have h0 := isUnit_mul_inv u0
  have h1 := isUnit_mul_inv u1
  have h2 := isUnit_mul_inv u2
  have h3 := isUnit_mul_inv u3
  have hcoef' :
      f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 -
      -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) +
      u0.unit⁻¹.1 * u1.unit⁻¹.1 = 0 := by
    calc f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 -
            -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) + u0.unit⁻¹.1 * u1.unit⁻¹.1
        = (f 0 * f 4 + f 1 * f 5 + f 2 * f 3) *
            (u0.unit⁻¹.1 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) := by
          linear_combination
            -(f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * h0 -
            (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * h1 -
            (u0.unit⁻¹.1 * u1.unit⁻¹.1 * u3.unit⁻¹.1 * f 3) * h2 -
            (u0.unit⁻¹.1 * u1.unit⁻¹.1) * h3
      _ = 0 := by
          have : f 0 * f 4 + f 1 * f 5 + f 2 * f 3 = 0 := by linear_combination hrel
          rw [this, zero_mul]
  calc f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * W -
        -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * W + u0.unit⁻¹.1 * u1.unit⁻¹.1 * W
      = (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 -
          -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) + u0.unit⁻¹.1 * u1.unit⁻¹.1) * W := by
        ring
    _ = 0 := by rw [hcoef', zero_mul]

/-- Cleared-denominator polynomial form of `16 * f4^2 * wedgeTS`: zero inverses! -/
private def clearedW (f4 f4t f4s : A) (da : ℤ) (x xt xs : A) (db : ℤ) (y yt ys : A) : A :=
  (4 * f4 * xt - (da : A) * x * f4t) * (4 * f4 * ys - (db : A) * y * f4s) -
  (4 * f4 * yt - (db : A) * y * f4t) * (4 * f4 * xs - (da : A) * x * f4s)

private lemma mul_wedgeTS_eq_clearedW (f4 : A) (u4 : IsUnit f4) (da : ℤ) (x xt : A) (xz : Fin 5 → A)
    (db : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A) (s : Fin 5) :
    16 * f4 ^ 2 * wedgeTS (K := K) f4 u4 da x xt xz db y yt yz f4t f4z s =
      clearedW f4 f4t (f4z s) da x xt (xz s) db y yt (yz s) := by
  have hT : ∀ (d : ℤ) (w wt : A),
      4 * f4 * covT (K := K) f4 u4 d w wt f4t = 4 * f4 * wt - (d : A) * w * f4t := by
    intro d w wt
    unfold covT
    rw [Algebra.smul_def, mul_sub]
    have h4 : (4 : A) * algebraMap K A ((d : K) / 4) = (d : A) := by
      have : (4 : A) = algebraMap K A 4 := (map_ofNat (algebraMap K A) 4).symm
      rw [this, ← map_mul, mul_div_cancel₀ _ (by norm_num : (4 : K) ≠ 0), map_intCast]
    have hu := isUnit_mul_inv u4
    calc 4 * f4 * wt - 4 * f4 * (algebraMap K A ((d : K) / 4) * (w * u4.unit⁻¹.1 * f4t))
        = 4 * f4 * wt - ((4 : A) * algebraMap K A ((d : K) / 4)) * (f4 * u4.unit⁻¹.1) * w * f4t := by
          ring
      _ = 4 * f4 * wt - (d : A) * w * f4t := by rw [h4, hu, mul_one]
  have hS : ∀ (d : ℤ) (w : A) (wz : Fin 5 → A),
      4 * f4 * covS (K := K) f4 u4 d w wz f4z s = 4 * f4 * wz s - (d : A) * w * f4z s := by
    intro d w wz
    unfold covS
    rw [Algebra.smul_def, mul_sub]
    have h4 : (4 : A) * algebraMap K A ((d : K) / 4) = (d : A) := by
      have : (4 : A) = algebraMap K A 4 := (map_ofNat (algebraMap K A) 4).symm
      rw [this, ← map_mul, mul_div_cancel₀ _ (by norm_num : (4 : K) ≠ 0), map_intCast]
    have hu := isUnit_mul_inv u4
    calc 4 * f4 * wz s - 4 * f4 * (algebraMap K A ((d : K) / 4) * (w * u4.unit⁻¹.1 * f4z s))
        = 4 * f4 * wz s - ((4 : A) * algebraMap K A ((d : K) / 4)) * (f4 * u4.unit⁻¹.1) * w * f4z s := by
          ring
      _ = 4 * f4 * wz s - (d : A) * w * f4z s := by rw [h4, hu, mul_one]
  unfold wedgeTS clearedW
  calc 16 * f4 ^ 2 *
        (covT (K := K) f4 u4 da x xt f4t * covS (K := K) f4 u4 db y yz f4z s -
          covT (K := K) f4 u4 db y yt f4t * covS (K := K) f4 u4 da x xz f4z s)
      = (4 * f4 * covT (K := K) f4 u4 da x xt f4t) * (4 * f4 * covS (K := K) f4 u4 db y yz f4z s) -
        (4 * f4 * covT (K := K) f4 u4 db y yt f4t) * (4 * f4 * covS (K := K) f4 u4 da x xz f4z s) := by
          ring
    _ = _ := by rw [hT, hS, hT, hS]

private lemma cech_cA_0134 {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A} {Gs : A} (s : Fin 5)
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hdt : ft 2 * f 3 + f 2 * ft 3 + ft 0 * f 4 + f 0 * ft 4 + ft 1 * f 5 + f 1 * ft 5 = 0)
    (hds : fz 2 s * f 3 + f 2 * fz 3 s + fz 0 s * f 4 + f 0 * fz 4 s + fz 1 s * f 5 + f 1 * fz 5 s = Gs)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawCA134 (K := K) f ft fz u1 u3 u4 s - rawCA034 (K := K) f ft fz u0 u3 u4 s +
      rawCA014 (K := K) f ft fz u0 u1 u4 s - rawCA013 (K := K) f ft fz u0 u1 u3 s =
    (ft 1 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 -
      (3 / 4 : K) • (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2)) * Gs := by
  have h64unit : IsUnit (64 : A) := by
    have : IsUnit (64 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using this.map (algebraMap K A)
  apply sub_eq_zero.mp
  apply clear_unit h64unit
  apply clear_unit (u0.mul (u1.mul ((u3.pow 2).mul (u4.pow 3))))
  have h0 := isUnit_mul_inv u0
  have h1 := isUnit_mul_inv u1
  have h3 := isUnit_mul_inv u3
  have h4 := isUnit_mul_inv u4
  have hKhalf : (4 : A) * algebraMap K A (-(1 / 2 : K)) = -2 := by
    rw [(map_ofNat (algebraMap K A) 4).symm, ← map_mul,
      show (4 : K) * -(1 / 2 : K) = -2 by norm_num, map_neg, map_ofNat]
  have hK34 : (4 : A) * algebraMap K A (3 / 4 : K) = 3 := by
    rw [(map_ofNat (algebraMap K A) 4).symm, ← map_mul,
      show (4 : K) * (3 / 4 : K) = 3 by norm_num, map_ofNat]
  have hK48 : (64 : A) * algebraMap K A (3 / 4 : K) = 48 := by
    rw [(map_ofNat (algebraMap K A) 64).symm, ← map_mul,
      show (64 : K) * (3 / 4 : K) = 48 by norm_num, map_ofNat]
  have ht134 : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * rawCA134 (K := K) f ft fz u1 u3 u4 s =
      -2 * f 0 * f 3 * f 4 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 3) (ft 3) (fz 3 s) := by
    unfold rawCA134
    rw [Algebra.smul_def, ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4]
    set W := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
          (algebraMap K A (-(1 / 2 : K)) * (u1.unit⁻¹.1 * u3.unit⁻¹.1 * W))
        = ((4 : A) * algebraMap K A (-(1 / 2 : K))) * f 0 * (f 1 * u1.unit⁻¹.1) *
            (f 3 * u3.unit⁻¹.1) * f 3 * f 4 * (16 * f 4 ^ 2 * W) := by ring
      _ = _ := by rw [hKhalf, h1, h3]; ring
  have ht034 : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * rawCA034 (K := K) f ft fz u0 u3 u4 s =
      3 * f 1 * f 3 * f 4 *
        clearedW (f 4) (ft 4) (fz 4 s) 2 (f 0) (ft 0) (fz 0 s) 4 (f 3) (ft 3) (fz 3 s) +
      4 * f 1 * f 3 * f 5 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 3) (ft 3) (fz 3 s) -
      4 * f 1 * f 3 ^ 2 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 3 (f 5) (ft 5) (fz 5 s) := by
    unfold rawCA034
    rw [Algebra.smul_def, mul_sub, mul_add,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 2,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3]
    set W1 := wedgeTS (K := K) (f 4) u4 2 (f 0) (ft 0) (fz 0) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    set W2 := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    set W3 := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3 (f 5) (ft 5) (fz 5) (ft 4) (fz 4) s
    congr 1
    · congr 1
      · calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
              (algebraMap K A (3 / 4 : K) * (u0.unit⁻¹.1 * u3.unit⁻¹.1 * W1))
            = ((4 : A) * algebraMap K A (3 / 4 : K)) * (f 0 * u0.unit⁻¹.1) * f 1 *
                (f 3 * u3.unit⁻¹.1) * f 3 * f 4 * (16 * f 4 ^ 2 * W1) := by ring
          _ = _ := by rw [hK34, h0, h3]; ring
      · calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
              (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * W2)
            = 4 * (f 0 * u0.unit⁻¹.1) * f 1 * (f 3 * u3.unit⁻¹.1) * f 3 * (f 4 * u4.unit⁻¹.1) *
                f 5 * (16 * f 4 ^ 2 * W2) := by ring
          _ = _ := by rw [h0, h3, h4]; ring
    · calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * (u0.unit⁻¹.1 * u4.unit⁻¹.1 * W3)
          = 4 * (f 0 * u0.unit⁻¹.1) * f 1 * f 3 ^ 2 * (f 4 * u4.unit⁻¹.1) * (16 * f 4 ^ 2 * W3) := by
            ring
        _ = _ := by rw [h0, h4]; ring
  have ht014 : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * rawCA014 (K := K) f ft fz u0 u1 u4 s =
      -4 * f 3 ^ 3 *
        clearedW (f 4) (ft 4) (fz 4 s) 2 (f 2) (ft 2) (fz 2 s) 3 (f 1) (ft 1) (fz 1 s) := by
    unfold rawCA014 rawCA123
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4]
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set W := wedgeTS (K := K) (f 4) u4 2 (f 2) (ft 2) (fz 2) 3 (f 1) (ft 1) (fz 1) (ft 4) (fz 4) s
    calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
          (-(f 3 * u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * W))
        = -4 * (f 0 * u0.unit⁻¹.1) * (f 1 * u1.unit⁻¹.1) * f 3 ^ 3 * (f 4 * u4.unit⁻¹.1) *
            (16 * f 4 ^ 2 * W) := by ring
      _ = _ := by rw [h0, h1, h4]; ring
  have ht013 : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * rawCA013 (K := K) f ft fz u0 u1 u3 s =
      4 * f 4 ^ 3 *
        clearedW (f 3) (ft 3) (fz 3 s) 2 (f 0) (ft 0) (fz 0 s) 3 (f 1) (ft 1) (fz 1 s) := by
    unfold rawCA013
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3]
    set W := wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s
    calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * (u0.unit⁻¹.1 * u1.unit⁻¹.1 * W)
        = 4 * (f 0 * u0.unit⁻¹.1) * (f 1 * u1.unit⁻¹.1) * f 4 ^ 3 * (16 * f 3 ^ 2 * W) := by ring
      _ = _ := by rw [h0, h1]; ring
  have htrhs : 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
        ((ft 1 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 -
          (3 / 4 : K) • (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2)) * Gs) =
      (64 * f 3 ^ 2 * f 4 ^ 2 * ft 1 - 48 * f 1 * f 3 ^ 2 * f 4 * ft 4) * Gs := by
    rw [Algebra.smul_def]
    calc 64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) *
          ((ft 1 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 -
            algebraMap K A (3 / 4 : K) * (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2)) * Gs)
        = (64 * (f 0 * u0.unit⁻¹.1) * (f 1 * u1.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) * f 3 ^ 2 * f 4 ^ 2 * ft 1 -
            ((64 : A) * algebraMap K A (3 / 4 : K)) * (f 0 * u0.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) ^ 2 *
              f 1 * f 3 ^ 2 * f 4 * ft 4) * Gs := by ring
      _ = _ := by rw [hK48, h0, h1, h4]; ring
  have hre : ∀ x : A, (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * (64 * x) =
      64 * (f 0 * (f 1 * (f 3 ^ 2 * f 4 ^ 3))) * x := fun x => by ring
  rw [hre, mul_sub, mul_sub, mul_add, mul_sub, ht134, ht034, ht014, ht013, htrhs, ← hds]
  unfold clearedW
  simp only [Int.cast_ofNat]
  linear_combination
    (16 * f 3 ^ 2 * f 4 * (3 * f 1 * fz 4 s - 4 * f 4 * fz 1 s)) * hdt +
    (16 * f 3 * f 4 * (3 * f 1 * fz 3 s * ft 4 - 3 * f 1 * fz 4 s * ft 3 +
      2 * f 3 * fz 1 s * ft 4 - 2 * f 3 * fz 4 s * ft 1 +
      4 * f 4 * fz 1 s * ft 3 - 4 * f 4 * fz 3 s * ft 1)) * hrel

private lemma cech_cA_0234 {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A} {Gs : A} (s : Fin 5)
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hdt : ft 2 * f 3 + f 2 * ft 3 + ft 0 * f 4 + f 0 * ft 4 + ft 1 * f 5 + f 1 * ft 5 = 0)
    (hds : fz 2 s * f 3 + f 2 * fz 3 s + fz 0 s * f 4 + f 0 * fz 4 s + fz 1 s * f 5 + f 1 * fz 5 s = Gs)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawCA234 (K := K) f ft fz u2 u3 u4 s - rawCA034 (K := K) f ft fz u0 u3 u4 s +
      rawCA024 (K := K) f ft fz u0 u2 u4 s - rawCA023 (K := K) f ft fz u0 u2 u3 s =
    ((-(ft 1 * f 5)) * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
      (3 / 4 : K) • (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2) -
      (3 / 4 : K) • (ft 3 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2)) * Gs := by
  have h64unit : IsUnit (64 : A) := by
    have : IsUnit (64 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using this.map (algebraMap K A)
  apply sub_eq_zero.mp
  apply clear_unit h64unit
  apply clear_unit (u0.mul (u2.mul ((u3.pow 3).mul (u4.pow 3))))
  have h0 := isUnit_mul_inv u0
  have h2 := isUnit_mul_inv u2
  have h3 := isUnit_mul_inv u3
  have h4 := isUnit_mul_inv u4
  have hK34 : (4 : A) * algebraMap K A (3 / 4 : K) = 3 := by
    rw [(map_ofNat (algebraMap K A) 4).symm, ← map_mul,
      show (4 : K) * (3 / 4 : K) = 3 by norm_num, map_ofNat]
  have hK48 : (64 : A) * algebraMap K A (3 / 4 : K) = 48 := by
    rw [(map_ofNat (algebraMap K A) 64).symm, ← map_mul,
      show (64 : K) * (3 / 4 : K) = 48 by norm_num, map_ofNat]
  have ht234 : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * rawCA234 (K := K) f ft fz u2 u3 u4 s =
      -(3 * f 0 * f 3 * f 4 ^ 2 *
          clearedW (f 3) (ft 3) (fz 3 s) 2 (f 2) (ft 2) (fz 2 s) 4 (f 4) (ft 4) (fz 4 s) +
        4 * f 0 * f 5 * f 4 ^ 2 *
          clearedW (f 3) (ft 3) (fz 3 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 4) (ft 4) (fz 4 s) -
        4 * f 0 * f 4 ^ 3 *
          clearedW (f 3) (ft 3) (fz 3 s) 3 (f 1) (ft 1) (fz 1 s) 3 (f 5) (ft 5) (fz 5 s)) := by
    unfold rawCA234 rawCA034
    rw [Algebra.smul_def, mul_neg, mul_sub, mul_add]
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3 2,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 4,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 3]
    set W1 := wedgeTS (K := K) (f 3) u3 2 (f 2) (ft 2) (fz 2) 4 (f 4) (ft 4) (fz 4) (ft 3) (fz 3) s
    set W2 := wedgeTS (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 4 (f 4) (ft 4) (fz 4) (ft 3) (fz 3) s
    set W3 := wedgeTS (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 3 (f 5) (ft 5) (fz 5) (ft 3) (fz 3) s
    congr 1; congr 1
    · congr 1
      · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
              (algebraMap K A (3 / 4 : K) * (u2.unit⁻¹.1 * u4.unit⁻¹.1 * W1))
            = ((4 : A) * algebraMap K A (3 / 4 : K)) * f 0 * (f 2 * u2.unit⁻¹.1) *
                (f 4 * u4.unit⁻¹.1) * f 3 * f 4 ^ 2 * (16 * f 3 ^ 2 * W1) := by ring
          _ = _ := by rw [hK34, h2, h4]; ring
      · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
              (f 5 * u2.unit⁻¹.1 * u4.unit⁻¹.1 * u3.unit⁻¹.1 * W2)
            = 4 * f 0 * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) *
                f 5 * f 4 ^ 2 * (16 * f 3 ^ 2 * W2) := by ring
          _ = _ := by rw [h2, h3, h4]; ring
    · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * (u2.unit⁻¹.1 * u3.unit⁻¹.1 * W3)
          = 4 * f 0 * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * f 4 ^ 3 * (16 * f 3 ^ 2 * W3) := by
            ring
        _ = _ := by rw [h2, h3]; ring
  have ht034 : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * rawCA034 (K := K) f ft fz u0 u3 u4 s =
      3 * f 2 * f 3 ^ 2 * f 4 *
        clearedW (f 4) (ft 4) (fz 4 s) 2 (f 0) (ft 0) (fz 0 s) 4 (f 3) (ft 3) (fz 3 s) +
      4 * f 2 * f 5 * f 3 ^ 2 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 3) (ft 3) (fz 3 s) -
      4 * f 2 * f 3 ^ 3 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 3 (f 5) (ft 5) (fz 5 s) := by
    unfold rawCA034
    rw [Algebra.smul_def, mul_sub, mul_add,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 2,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4,
      ← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3]
    set W1 := wedgeTS (K := K) (f 4) u4 2 (f 0) (ft 0) (fz 0) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    set W2 := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    set W3 := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 3 (f 5) (ft 5) (fz 5) (ft 4) (fz 4) s
    congr 1
    · congr 1
      · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
              (algebraMap K A (3 / 4 : K) * (u0.unit⁻¹.1 * u3.unit⁻¹.1 * W1))
            = ((4 : A) * algebraMap K A (3 / 4 : K)) * (f 0 * u0.unit⁻¹.1) * f 2 *
                (f 3 * u3.unit⁻¹.1) * f 3 ^ 2 * f 4 * (16 * f 4 ^ 2 * W1) := by ring
          _ = _ := by rw [hK34, h0, h3]; ring
      · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
              (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * W2)
            = 4 * (f 0 * u0.unit⁻¹.1) * f 2 * (f 3 * u3.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) *
                f 5 * f 3 ^ 2 * (16 * f 4 ^ 2 * W2) := by ring
          _ = _ := by rw [h0, h3, h4]; ring
    · calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * (u0.unit⁻¹.1 * u4.unit⁻¹.1 * W3)
          = 4 * (f 0 * u0.unit⁻¹.1) * f 2 * f 3 ^ 3 * (f 4 * u4.unit⁻¹.1) * (16 * f 4 ^ 2 * W3) := by
            ring
        _ = _ := by rw [h0, h4]; ring
  have ht024 : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * rawCA024 (K := K) f ft fz u0 u2 u4 s =
      4 * f 5 * f 3 ^ 3 *
        clearedW (f 4) (ft 4) (fz 4 s) 2 (f 2) (ft 2) (fz 2 s) 3 (f 1) (ft 1) (fz 1 s) := by
    unfold rawCA024 rawCA023
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4]
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_mul, neg_neg]
    set W := wedgeTS (K := K) (f 4) u4 2 (f 2) (ft 2) (fz 2) 3 (f 1) (ft 1) (fz 1) (ft 4) (fz 4) s
    calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
          (f 5 * u2.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * W)
        = 4 * (f 0 * u0.unit⁻¹.1) * (f 2 * u2.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) *
            f 5 * f 3 ^ 3 * (16 * f 4 ^ 2 * W) := by ring
      _ = _ := by rw [h0, h2, h4]; ring
  have ht023 : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * rawCA023 (K := K) f ft fz u0 u2 u3 s =
      -(4 * f 5 * f 4 ^ 3 *
        clearedW (f 3) (ft 3) (fz 3 s) 2 (f 0) (ft 0) (fz 0 s) 3 (f 1) (ft 1) (fz 1 s)) := by
    unfold rawCA023
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3]
    set W := wedgeTS (K := K) (f 3) u3 2 (f 0) (ft 0) (fz 0) 3 (f 1) (ft 1) (fz 1) (ft 3) (fz 3) s
    calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
          (-(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * W)
        = -(4 * (f 0 * u0.unit⁻¹.1) * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) *
            f 5 * f 4 ^ 3 * (16 * f 3 ^ 2 * W)) := by ring
      _ = _ := by rw [h0, h2, h3]; ring
  have htrhs : 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
        (((-(ft 1 * f 5)) * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
          (3 / 4 : K) • (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2) -
          (3 / 4 : K) • (ft 3 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2)) * Gs) =
      (-64 * ft 1 * f 5 * f 3 ^ 2 * f 4 ^ 2 - 48 * ft 4 * f 2 * f 3 ^ 3 * f 4 -
        48 * ft 3 * f 0 * f 3 * f 4 ^ 3) * Gs := by
    rw [Algebra.smul_def, Algebra.smul_def]
    calc 64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) *
          (((-(ft 1 * f 5)) * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
            algebraMap K A (3 / 4 : K) * (ft 4 * u0.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2) -
            algebraMap K A (3 / 4 : K) * (ft 3 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2)) * Gs)
        = (-64 * (f 0 * u0.unit⁻¹.1) * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) *
              (f 4 * u4.unit⁻¹.1) * ft 1 * f 5 * f 3 ^ 2 * f 4 ^ 2 -
            ((64 : A) * algebraMap K A (3 / 4 : K)) * (f 0 * u0.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) ^ 2 *
              ft 4 * f 2 * f 3 ^ 3 * f 4 -
            ((64 : A) * algebraMap K A (3 / 4 : K)) * (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) ^ 2 *
              ft 3 * f 0 * f 3 * f 4 ^ 3) * Gs := by ring
      _ = _ := by rw [hK48, h0, h2, h3, h4]; ring
  have hre : ∀ x : A, (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * (64 * x) =
      64 * (f 0 * (f 2 * (f 3 ^ 3 * f 4 ^ 3))) * x := fun x => by ring
  rw [hre, mul_sub, mul_sub, mul_add, mul_sub, ht234, ht034, ht024, ht023, htrhs, ← hds]
  unfold clearedW
  simp only [Int.cast_ofNat]
  linear_combination
    (-16 * f 3 * f 4 * (3 * f 1 * f 4 * f 5 * fz 3 s - 3 * f 2 * f 3 ^ 2 * fz 4 s +
      3 * f 2 * f 3 * f 4 * fz 3 s - 4 * f 3 * f 4 * f 5 * fz 1 s)) * hdt +
    (16 * f 3 * f 4 * (3 * f 0 * f 4 * fz 4 s * ft 3 + 3 * f 1 * f 4 * fz 3 s * ft 5 +
      3 * f 2 * f 3 * fz 3 s * ft 4 - 3 * f 2 * f 3 * fz 4 s * ft 3 +
      3 * f 2 * f 4 * fz 3 s * ft 3 + 3 * f 3 ^ 2 * fz 2 s * ft 4 -
      3 * f 3 ^ 2 * fz 4 s * ft 2 - 4 * f 3 * f 4 * fz 1 s * ft 5 +
      3 * f 3 * f 4 * fz 3 s * ft 2 + 4 * f 3 * f 4 * fz 5 s * ft 1 +
      3 * f 4 ^ 2 * fz 0 s * ft 3 + 3 * f 4 * f 5 * fz 3 s * ft 1)) * hrel

private lemma rawCA134_swap {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A}
    (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) (s : Fin 5) :
    rawCA134 (K := K) (swapF f) (swapF ft) (swapF fz) u1 u4 u3 s =
      -rawCA134 (K := K) f ft fz u1 u3 u4 s := by
  have h16 : IsUnit (16 : A) := by
    have : IsUnit (16 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using this.map (algebraMap K A)
  apply sub_eq_zero.mp
  apply clear_unit h16
  apply clear_unit (u1.mul ((u3.pow 2).mul (u4.pow 2)))
  have h1 := isUnit_mul_inv u1
  have h3 := isUnit_mul_inv u3
  have h4 := isUnit_mul_inv u4
  rw [sub_neg_eq_add, mul_add, mul_add]
  unfold rawCA134
  simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def]
  have hL : f 1 * (f 3 ^ 2 * f 4 ^ 2) * (16 * (algebraMap K A (-(1 / 2 : K)) *
        (u1.unit⁻¹.1 * u4.unit⁻¹.1 *
          wedgeTS (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 4 (f 4) (ft 4) (fz 4) (ft 3) (fz 3) s))) =
      algebraMap K A (-(1 / 2 : K)) * f 4 *
        clearedW (f 3) (ft 3) (fz 3 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 4) (ft 4) (fz 4 s) := by
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 3) u3]
    set W := wedgeTS (K := K) (f 3) u3 3 (f 1) (ft 1) (fz 1) 4 (f 4) (ft 4) (fz 4) (ft 3) (fz 3) s
    calc f 1 * (f 3 ^ 2 * f 4 ^ 2) * (16 * (algebraMap K A (-(1 / 2 : K)) * (u1.unit⁻¹.1 * u4.unit⁻¹.1 * W)))
        = algebraMap K A (-(1 / 2 : K)) * (f 1 * u1.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) * f 4 *
            (16 * f 3 ^ 2 * W) := by ring
      _ = _ := by rw [h1, h4]; ring
  have hR : f 1 * (f 3 ^ 2 * f 4 ^ 2) * (16 * (algebraMap K A (-(1 / 2 : K)) *
        (u1.unit⁻¹.1 * u3.unit⁻¹.1 *
          wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s))) =
      algebraMap K A (-(1 / 2 : K)) * f 3 *
        clearedW (f 4) (ft 4) (fz 4 s) 3 (f 1) (ft 1) (fz 1 s) 4 (f 3) (ft 3) (fz 3 s) := by
    rw [← mul_wedgeTS_eq_clearedW (K := K) (f 4) u4]
    set W := wedgeTS (K := K) (f 4) u4 3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4) s
    calc f 1 * (f 3 ^ 2 * f 4 ^ 2) * (16 * (algebraMap K A (-(1 / 2 : K)) * (u1.unit⁻¹.1 * u3.unit⁻¹.1 * W)))
        = algebraMap K A (-(1 / 2 : K)) * (f 1 * u1.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * f 3 *
            (16 * f 4 ^ 2 * W) := by ring
      _ = _ := by rw [h1, h3]; ring
  rw [hL, hR]
  unfold clearedW
  simp only [Int.cast_ofNat]
  ring

/-- **Master Ambient Čech Identity (`δ(cGysinA)(i,j,k,l)(s) = lambda3(i,j,k,l) * G_s`):**
Holds for ALL `i j k l : Fin 5` (on the intersection where `f i, f j, f k, f l` are units) and
ALL `s : Fin 5`! -/
theorem cGysinA_cech {f ft : Fin 6 → A} {fz : Fin 6 → Fin 5 → A} {G : Fin 5 → A}
    (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (hdt : ft 2 * f 3 + f 2 * ft 3 + ft 0 * f 4 + f 0 * ft 4 + ft 1 * f 5 + f 1 * ft 5 = 0)
    (hds : ∀ s : Fin 5,
      fz 2 s * f 3 + f 2 * fz 3 s + fz 0 s * f 4 + f 0 * fz 4 s + fz 1 s * f 5 + f 1 * fz 5 s = G s)
    {i j k l : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc))
    (uk : IsUnit (f k.castSucc)) (ul : IsUnit (f l.castSucc)) (s : Fin 5) :
    cGysinA (K := K) f ft fz j k l s - cGysinA (K := K) f ft fz i k l s +
      cGysinA (K := K) f ft fz i j l s - cGysinA (K := K) f ft fz i j k s =
    lambda3 (K := K) f ft i j k l * G s := by
  have hrel_swap : swapF f 2 * swapF f 3 + swapF f 0 * swapF f 4 + swapF f 1 * swapF f 5 = 0 := by
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hrel
  have hdt_swap : swapF ft 2 * swapF f 3 + swapF f 2 * swapF ft 3 + swapF ft 0 * swapF f 4 +
      swapF f 0 * swapF ft 4 + swapF ft 1 * swapF f 5 + swapF f 1 * swapF ft 5 = 0 := by
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hdt
  have hds_swap : swapF fz 2 s * swapF f 3 + swapF f 2 * swapF fz 3 s + swapF fz 0 s * swapF f 4 +
      swapF f 0 * swapF fz 4 s + swapF fz 1 s * swapF f 5 + swapF f 1 * swapF fz 5 s = G s := by
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hds s
  refine alt3_cech_eq_alt4
    (fun a b c => cGysinA (K := K) f ft fz a b c s)
    (fun a b c d => lambda3 (K := K) f ft a b c d * G s)
    (fun a b c => cGysinA_swap01 f ft fz a b c s)
    (fun a b c => cGysinA_swap12 f ft fz a b c s)
    (fun a c => cGysinA_diag01 f ft fz a c s)
    (fun a b c d => by rw [lambda3, alt4_swap01, neg_mul]; rfl)
    (fun a b c d => by rw [lambda3, alt4_swap12, neg_mul]; rfl)
    (fun a b c d => by rw [lambda3, alt4_swap23, neg_mul]; rfl)
    (fun a b c d h => by rw [lambda3, alt4_eq_zero_of_eq _ h, zero_mul])
    (fun a : Fin 5 => IsUnit (f a.castSucc)) ?_ ?_ ?_ ?_ ?_ ui uj uk ul
  · intro u0 u1 u2 u3
    have hlam : lambda3 (K := K) f ft 0 1 2 3 = 0 := by
      rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]; rfl
    rw [hlam, zero_mul]
    simp only [cGysinA, show (1 : Fin 5) < 2 by decide, show (2 : Fin 5) < 3 by decide,
      show (0 : Fin 5) < 2 by decide, show (0 : Fin 5) < 1 by decide, show (1 : Fin 5) < 3 by decide,
      and_self, ↓reduceIte, cGysinAOrd, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).1 = 3 by rfl]
    have h0 : IsUnit (f 0) := u0; have h1 : IsUnit (f 1) := u1
    have h2 : IsUnit (f 2) := u2; have h3 : IsUnit (f 3) := u3
    simp only [h0, h1, h2, h3, and_self, ↓reduceDIte, sub_zero]
    exact cech_cA_0123 hrel h0 h1 h2 h3 s
  · intro u0 u1 u2 u4
    have hlam : lambda3 (K := K) f ft 0 1 2 4 = 0 := by
      rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]; rfl
    rw [hlam, zero_mul]
    simp only [cGysinA, show (1 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 2 by decide, show (0 : Fin 5) < 1 by decide, show (1 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, cGysinAOrd, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (4 : Fin 5).1 = 4 by rfl]
    have h0 : IsUnit (f 0) := u0; have h1 : IsUnit (f 1) := u1
    have h2 : IsUnit (f 2) := u2; have h4 : IsUnit (f 4) := u4
    simp only [h0, h1, h2, h4, and_self, ↓reduceDIte, sub_zero]
    unfold rawCA124 rawCA024 rawCA014
    have hsw := cech_cA_0123 (K := K) (ft := swapF ft) (fz := swapF fz) hrel_swap h2 h1 h0 h4 s
    linear_combination -hsw
  · intro u0 u1 u3 u4
    have h0 : IsUnit (f 0) := u0; have h1 : IsUnit (f 1) := u1
    have h3 : IsUnit (f 3) := u3; have h4 : IsUnit (f 4) := u4
    rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [cGysinA, show (1 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 3 by decide, show (0 : Fin 5) < 1 by decide, show (1 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, cGysinAOrd, lambda3Ord, Fin.val_zero, Fin.val_one,
      show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      h0, h1, h3, h4, and_self, ↓reduceDIte]
    exact cech_cA_0134 s hrel hdt (hds s) h0 h1 h3 h4
  · intro u1 u2 u3 u4
    have h1 : IsUnit (f 1) := u1; have h2 : IsUnit (f 2) := u2
    have h3 : IsUnit (f 3) := u3; have h4 : IsUnit (f 4) := u4
    rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [cGysinA, show (2 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (1 : Fin 5) < 3 by decide, show (1 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, cGysinAOrd, lambda3Ord, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      h1, h2, h3, h4, and_self, ↓reduceDIte]
    have hsw := cech_cA_0134 (K := K) s hrel_swap hdt_swap hds_swap h2 h1 h4 h3
    have h134 := rawCA134_swap (K := K) (f := f) (ft := ft) (fz := fz) h1 h3 h4 s
    have h034 : rawCA034 (K := K) (swapF f) (swapF ft) (swapF fz) h2 h4 h3 s =
        -rawCA234 (K := K) f ft fz h2 h3 h4 s := by unfold rawCA234; rw [neg_neg]
    have h014 : rawCA014 (K := K) (swapF f) (swapF ft) (swapF fz) h2 h1 h3 s =
        -rawCA123 (K := K) f ft fz h1 h2 h3 s := by
      unfold rawCA014 rawCA123
      simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h013 : rawCA013 (K := K) (swapF f) (swapF ft) (swapF fz) h2 h1 h4 s =
        -rawCA124 (K := K) f ft fz h1 h2 h4 s := by unfold rawCA124; rw [neg_neg]
    rw [h134, h034, h014, h013] at hsw
    simp only [swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsw
    linear_combination hsw
  · intro u0 u2 u3 u4
    have h0 : IsUnit (f 0) := u0; have h2 : IsUnit (f 2) := u2
    have h3 : IsUnit (f 3) := u3; have h4 : IsUnit (f 4) := u4
    rw [lambda3, alt4_of_lt _ (by decide) (by decide) (by decide)]
    simp only [cGysinA, show (2 : Fin 5) < 3 by decide, show (3 : Fin 5) < 4 by decide,
      show (0 : Fin 5) < 3 by decide, show (0 : Fin 5) < 2 by decide, show (2 : Fin 5) < 4 by decide,
      and_self, ↓reduceIte, cGysinAOrd, lambda3Ord, Fin.val_zero, Fin.val_two,
      show (3 : Fin 5).1 = 3 by rfl, show (4 : Fin 5).1 = 4 by rfl,
      h0, h2, h3, h4, and_self, ↓reduceDIte]
    exact cech_cA_0234 s hrel hdt (hds s) h0 h2 h3 h4

end CechProof

end FptGysinBindAlg

end

universe u v

theorem solution : FptGysinBindAlg.GysinBindAlgCechBundle.{u, v} where
  cGysinA_cech := FptGysinBindAlg.cGysinA_cech
