-- Prove2me | Theorems.hex_29.hex_cc.Thm_SymQStab_Half_Certificate_NewtonProfile_1
-- name    : SymQStab.Half.Certificate.NewtonProfile_1
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:18:24.703325+00:00
-- url     : https://prove2.me/theorems/29cccbb2-a3e0-56bf-8ec2-5255469193a8
-- title:
--   Ball arithmetic and real-domain bounds
-- statement:
--   Ball arithmetic and real-domain bounds. These estimates form the analytic part of the soundness proof for the certified Gaussian-profile evaluator used in the compact high-correlation comparison.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Profile/NewtonOk.lean#L27-L608

import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

theorem SymQStab.Half.Certificate.NewtonProfile_1 :
    (∀ {u : ℝ} (hu : u ≤ 37 / 10), (1 / 64 : ℝ) ≤ Real.exp (-u)) ∧
    (∀ {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2), Real.exp v ≤ 1 + 2 * v) ∧
    (erfInt_real_aux 2 < 9 / 10) ∧
    (43 / 100 < erfInt_real_aux (47 / 100) ∧ erfInt_real_aux (47 / 100) < 442 / 1000) ∧
    ((69 / 100 : ℝ) < erfInt_real_aux (89 / 100)) ∧
    ((8794 / 10000 : ℝ) < erfInt_real_aux (191 / 100)) ∧
    (∀ {c : ℝ}
    (hc0 : 1 / 256 - 2 / 2 ^ 96 ≤ c) (hc1 : c ≤ 1 / 4 + 2 / 2 ^ 96), 47 / 100 ≤ e_ext c ∧ e_ext c ≤ 191 / 100 ∧
    442 / 1000 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) ∧
    (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ 8794 / 10000) ∧
    (∀ {a b : ℝ} (hab : a ≤ b), a - erfInt_real_aux a ≤ b - erfInt_real_aux b) ∧
    (∀ (x n : ℕ), Nat.shiftLeft x n = x * 2 ^ n) ∧
    (∀ (x n : ℕ), Nat.shiftRight x n = x / 2 ^ n) ∧
    (∀ (x y : ℕ), Nat.div x y = x / y) ∧
    (∀ (m x : ℝ), |m| ≤ |x - m| + |x|) ∧
    (∀ (x : ℝ), |1 - x| ≤ 1 + |x|) ∧
    (∀ {x : B} (hok : x.ok = true) (hlb : 0 ≤ x.lbOf), B.nonneg x = true) ∧
    ((B.cO : ℝ) = 2 ^ 192) ∧
    ((B.cS : ℝ) = 2 ^ 96) ∧
    (∀ (a : B), (B.am a : ℝ) / 2 ^ 96 = |a.mid|) ∧
    (∀ {a b : B}
    (hb : |b.mid| ≤ 1024) (hab : |a.mid - b.mid| ≤ 1024), (B.sub a b).ok = band a.ok b.ok ∧ (B.sub a b).rad = a.rad + b.rad) ∧
    (∀ (a : B), 0 ≤ a.rad) ∧
    (∀ (a b : B), (B.div a b).ok = band a.ok (band b.ok (B.invV b))) ∧
    (∀ (x n : ℕ), ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
    (x : ℝ) ≤ ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n) ∧
    (∀ (x d : ℕ) (hd : 0 < d), ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) ≤ ((x / d : ℕ) + 1) * d) ∧
    (∀ {a b : B} {A K : ℝ}
    (hA : |a.mid| + a.rad ≤ A) (hK : |b.mid| + b.rad ≤ K)
    (hA8 : A ≤ 8) (hK512 : K ≤ 512), (B.mul a b).ok = band a.ok b.ok ∧
    (B.mul a b).rad ≤ A * b.rad + K * a.rad + 4 / 2 ^ 96) ∧
    (∀ {a : B} {K : ℝ} (hK : |a.mid| + a.rad ≤ K), (B.sq a).ok = a.ok ∧ (B.sq a).rad ≤ 2 * K * a.rad + 2 / 2 ^ 96) ∧
    (∀ {a b : B}
    (haR : a.R = 0) (hbR : b.R = 0) (hle : a.M ≤ b.M), (B.hull a b).ok = band a.ok b.ok ∧
    (B.hull a b).rad ≤ (b.mid - a.mid) / 2 + 3 / 2 ^ 96 ∧
    a.mid - 3 / 2 ^ 96 ≤ (B.hull a b).lbOf ∧
    (B.hull a b).ubOf ≤ b.mid + 3 / 2 ^ 96) := by sorry
