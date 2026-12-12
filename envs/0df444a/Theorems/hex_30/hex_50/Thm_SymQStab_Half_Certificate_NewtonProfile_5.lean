-- Prove2me | Theorems.hex_30.hex_50.Thm_SymQStab_Half_Certificate_NewtonProfile_5
-- name    : SymQStab.Half.Certificate.NewtonProfile_5
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:59.123163+00:00
-- url     : https://prove2.me/theorems/305057f2-2ec0-5cf5-b9b2-afc1a706a495
-- title:
--   Error and contraction estimates for the fixed-point Newton step
-- statement:
--   Error and contraction estimates for the fixed-point Newton step. These estimates form the analytic part of the soundness proof for the certified Gaussian-profile evaluator used in the compact high-correlation comparison.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Profile/NewtonOk.lean#L2145-L2235

import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases
import Definitions.hex_69.hex_8a.Def_YuHalf_Profile_NewtonFormulas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

theorem SymQStab.Half.Certificate.NewtonProfile_5 :
    (∀ {t60 x60 n : ℕ} {eStar Wx D U P D_split D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (_hDs_lo : 0 ≤ D_split) (_hDs_hi : D_split ≤ D) (_hDs_191 : D_split ≤ 191 / 100)
    (hWD1 : (Wx / 2) * D_split + D_split ^ 2 / 4 ≤ 1)
    (hWD2 : ((191 / 100 - D_split) / 2) * D + D ^ 2 / 4 ≤ 1)
    (hD'_poly1 : polyQPrim (Wx / 2) D_split + P ≤ D')
    (hD'_poly2 : polyQPrim ((191 / 100 - D_split) / 2) D + P ≤ D')
    (hD'_quad : 4 * U ^ 2 + P ≤ D'), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P) ∧
    (∀ {t60 x60 n : ℕ} {eStar Wx D U P D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (hD'_left : 2 * D ^ 2 + P ≤ D') (hD'_quad : 4 * U ^ 2 + P ≤ D'), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P) := by sorry
