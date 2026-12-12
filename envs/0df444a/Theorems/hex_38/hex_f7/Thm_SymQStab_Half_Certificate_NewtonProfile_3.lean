-- Prove2me | Theorems.hex_38.hex_f7.Thm_SymQStab_Half_Certificate_NewtonProfile_3
-- name    : SymQStab.Half.Certificate.NewtonProfile_3
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:25:12.593877+00:00
-- url     : https://prove2.me/theorems/38f7e608-ce9d-502f-a0a9-ac06c330907b
-- title:
--   Fixed-point Horner evaluation for the Newton iteration
-- statement:
--   Fixed-point Horner evaluation for the Newton iteration. These estimates form the analytic part of the soundness proof for the certified Gaussian-profile evaluator used in the compact high-correlation comparison.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Profile/NewtonOk.lean#L1115-L1559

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

theorem SymQStab.Half.Certificate.NewtonProfile_3 :
    (∀ {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 4)
    {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b), w ^ b / (b.factorial : ℝ) ≤ w ^ a / (a.factorial : ℝ)) ∧
    (∀ {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10), |(expNeg60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      expPartSum (n + 1) ((w60 : ℝ) / 2 ^ 60)| ≤ 150 / 2 ^ 60) ∧
    (∀ {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10), erfQ60Loop w60 n (Nat.shiftLeft 1 60) ≤ 2 ^ 60 ∧
    |(erfQ60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      erfTail ((w60 : ℝ) / 2 ^ 60) 0 n| ≤ 20 / 2 ^ 60) := by sorry
