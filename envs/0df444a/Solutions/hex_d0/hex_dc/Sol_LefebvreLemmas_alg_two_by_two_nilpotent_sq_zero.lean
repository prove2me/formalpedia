-- Prove2me | solution 1 for LefebvreLemmas.alg_two_by_two_nilpotent_sq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:43:13.073705+00:00
-- url     : https://prove2.me/submissions/04f37052-801a-4a9a-9001-6b3a02f7570a

import Mathlib

set_option autoImplicit false
theorem solution {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (k : ℕ) (hk : A ^ k = 0) :
    A * A = 0 := by
  have hn : IsNilpotent A := ⟨k, hk⟩
  have hc := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn
  have he := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp hc)
  have hh := A.aeval_self_charpoly
  rw [he] at hh
  simpa [pow_two] using hh
