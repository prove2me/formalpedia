-- Prove2me | solution 1 for PlancherelHookResolventSharp.wn_order5_operator_factorization_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:10:47.483154+00:00
-- url     : https://prove2.me/submissions/e2074216-094a-4368-bf32-5bfc6a1f3fc9

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96
import Theorems.hex_4a.hex_0a.Thm_PlancherelHookResolventSharp_int_pow2
import Theorems.hex_cf.hex_ae.Thm_PlancherelHookResolventSharp_int_pow3
import Theorems.hex_87.hex_36.Thm_PlancherelHookResolventSharp_int_pow4

open PlancherelHookResolventSharp

theorem solution (n : Int) :
    -- (a) Exact divisibility c_j(n) = sum_{r=j}^5 w_r(n) = (n + j) * q_j(n) for j = 1..5
    ((n + 1) * (n^3 + 9*n^2 + 26*n + 24) = n^4 + 10*n^3 + 35*n^2 + 50*n + 24) ∧
    ((n + 2) * (-4*n^3 - 26*n^2 - 34*n + 24) = -4*n^4 - 34*n^3 - 86*n^2 - 44*n + 48) ∧
    ((n + 3) * (6*n^3 + 40*n^2 + 49*n - 60) = 6*n^4 + 58*n^3 + 169*n^2 + 87*n - 180) ∧
    ((n + 4) * (-4*n^3 - 38*n^2 - 116*n - 117) = -4*n^4 - 54*n^3 - 268*n^2 - 581*n - 468) ∧
    ((n + 5) * (n^3 + 15*n^2 + 75*n + 125) = n^4 + 20*n^3 + 150*n^2 + 500*n + 625) ∧
    -- (b) Exact 6-coefficient match: sum_{j=1}^5 q_j(n)*((n+j+1)F_{n+j} - (n+j)F_{n+j-1})
    --     = (n+4)*L_F(n) - (n+5)*L_F(n+1) (cleared of factor 1/2)
    (-(n + 1) * (n^3 + 9*n^2 + 26*n + 24) = (n + 4) * (-n^3 - 6*n^2 - 11*n - 6)) ∧
    ((n + 2) * (n^3 + 9*n^2 + 26*n + 24) - (n + 2) * (-4*n^3 - 26*n^2 - 34*n + 24) =
      (n + 4) * (4*n^3 + 15*n^2 - n - 30) - (n + 5) * (-n^3 - 9*n^2 - 26*n - 24)) ∧
    ((n + 3) * (-4*n^3 - 26*n^2 - 34*n + 24) - (n + 3) * (6*n^3 + 40*n^2 + 49*n - 60) =
      (n + 4) * (-6*n^3 - 25*n^2 - 5*n + 48) - (n + 5) * (4*n^3 + 27*n^2 + 41*n - 12)) ∧
    ((n + 4) * (6*n^3 + 40*n^2 + 49*n - 60) - (n + 4) * (-4*n^3 - 38*n^2 - 116*n - 117) =
      (n + 4) * (4*n^3 + 29*n^2 + 73*n + 72) - (n + 5) * (-6*n^3 - 43*n^2 - 73*n + 12)) ∧
    ((n + 5) * (-4*n^3 - 38*n^2 - 116*n - 117) - (n + 5) * (n^3 + 15*n^2 + 75*n + 125) =
      (n + 4) * (-n^3 - 13*n^2 - 56*n - 80) - (n + 5) * (4*n^3 + 41*n^2 + 143*n + 178)) ∧
    ((n + 6) * (n^3 + 15*n^2 + 75*n + 125) = -(n + 5) * (-n^3 - 16*n^2 - 85*n - 150)) ∧
    -- (c) Exact inhomogeneous RHS: (n + 4) * (-2) - (n + 5) * (-2) = 2 (hence L_W[W](n) = 1)
    ((n + 4) * (-2) - (n + 5) * (-2) = 2) := by
  have lin_mul : ∀ (a b c d e : Int) (p : Int),
      p = b * n^3 + c * n^2 + d * n + e →
      (n + a) * p =
      b * n^4 + (a * b + c) * n^3 + (a * c + d) * n^2 + (a * d + e) * n + a * e := by
    intro a b c d e p hp
    rw [hp, int_pow4, int_pow3, int_pow2]
    simp only [Int.add_mul, Int.mul_add]
    have h1 : n * (b * (n * n * n)) = b * (n * n * n * n) := by ac_rfl
    have h2 : n * (c * (n * n)) = c * (n * n * n) := by ac_rfl
    have h3 : n * (d * n) = d * (n * n) := by ac_rfl
    have h4 : a * (b * (n * n * n)) = a * b * (n * n * n) := (Int.mul_assoc _ _ _).symm
    have h5 : a * (c * (n * n)) = a * c * (n * n) := (Int.mul_assoc _ _ _).symm
    have h6 : a * (d * n) = a * d * n := (Int.mul_assoc _ _ _).symm
    have h7 : n * e = e * n := Int.mul_comm _ _
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := lin_mul 1 1 9 26 24 (n^3 + 9*n^2 + 26*n + 24) (by omega); omega
  · have := lin_mul 2 (-4) (-26) (-34) 24 (-4*n^3 - 26*n^2 - 34*n + 24) (by omega); omega
  · have := lin_mul 3 6 40 49 (-60) (6*n^3 + 40*n^2 + 49*n - 60) (by omega); omega
  · have := lin_mul 4 (-4) (-38) (-116) (-117) (-4*n^3 - 38*n^2 - 116*n - 117) (by omega); omega
  · have := lin_mul 5 1 15 75 125 (n^3 + 15*n^2 + 75*n + 125) (by omega); omega
  · have h1 := lin_mul 1 1 9 26 24 (n^3 + 9*n^2 + 26*n + 24) (by omega)
    have h2 := lin_mul 4 (-1) (-6) (-11) (-6) (-n^3 - 6*n^2 - 11*n - 6) (by omega)
    rw [Int.neg_mul]; omega
  · have h1 := lin_mul 2 1 9 26 24 (n^3 + 9*n^2 + 26*n + 24) (by omega)
    have h2 := lin_mul 2 (-4) (-26) (-34) 24 (-4*n^3 - 26*n^2 - 34*n + 24) (by omega)
    have h3 := lin_mul 4 4 15 (-1) (-30) (4*n^3 + 15*n^2 - n - 30) (by omega)
    have h4 := lin_mul 5 (-1) (-9) (-26) (-24) (-n^3 - 9*n^2 - 26*n - 24) (by omega)
    omega
  · have h1 := lin_mul 3 (-4) (-26) (-34) 24 (-4*n^3 - 26*n^2 - 34*n + 24) (by omega)
    have h2 := lin_mul 3 6 40 49 (-60) (6*n^3 + 40*n^2 + 49*n - 60) (by omega)
    have h3 := lin_mul 4 (-6) (-25) (-5) 48 (-6*n^3 - 25*n^2 - 5*n + 48) (by omega)
    have h4 := lin_mul 5 4 27 41 (-12) (4*n^3 + 27*n^2 + 41*n - 12) (by omega)
    omega
  · have h1 := lin_mul 4 6 40 49 (-60) (6*n^3 + 40*n^2 + 49*n - 60) (by omega)
    have h2 := lin_mul 4 (-4) (-38) (-116) (-117) (-4*n^3 - 38*n^2 - 116*n - 117) (by omega)
    have h3 := lin_mul 4 4 29 73 72 (4*n^3 + 29*n^2 + 73*n + 72) (by omega)
    have h4 := lin_mul 5 (-6) (-43) (-73) 12 (-6*n^3 - 43*n^2 - 73*n + 12) (by omega)
    omega
  · have h1 := lin_mul 5 (-4) (-38) (-116) (-117) (-4*n^3 - 38*n^2 - 116*n - 117) (by omega)
    have h2 := lin_mul 5 1 15 75 125 (n^3 + 15*n^2 + 75*n + 125) (by omega)
    have h3 := lin_mul 4 (-1) (-13) (-56) (-80) (-n^3 - 13*n^2 - 56*n - 80) (by omega)
    have h4 := lin_mul 5 4 41 143 178 (4*n^3 + 41*n^2 + 143*n + 178) (by omega)
    omega
  · have h1 := lin_mul 6 1 15 75 125 (n^3 + 15*n^2 + 75*n + 125) (by omega)
    have h2 := lin_mul 5 (-1) (-16) (-85) (-150) (-n^3 - 16*n^2 - 85*n - 150) (by omega)
    rw [Int.neg_mul]; omega
  · omega
