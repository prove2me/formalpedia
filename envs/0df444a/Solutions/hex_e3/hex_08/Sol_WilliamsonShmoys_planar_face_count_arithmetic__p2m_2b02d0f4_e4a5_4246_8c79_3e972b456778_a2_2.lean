-- Prove2me | solution 2 for WilliamsonShmoys.planar_face_count_arithmetic__p2m_2b02d0f4_e4a5_4246_8c79_3e972b456778_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:14:55.014581+00:00
-- url     : https://prove2.me/submissions/cfd174b9-6237-4cf1-a7e5-369050d1933f

import Mathlib

set_option autoImplicit false
theorem solution
    {F : Type} [Fintype F]
    (n e : ℕ) (length : F → ℕ)
    (hn : 3 ≤ n)
    (hEuler : (n : ℤ) - (e : ℤ) + (Fintype.card F : ℤ) = 2)
    (hIncidence : (∑ f : F, (length f : ℤ)) = 2 * (e : ℤ))
    (hTriangular : (∑ f : F, (length f : ℤ)) = 3 * (Fintype.card F : ℤ)) :
    e = 3 * n - 6 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
