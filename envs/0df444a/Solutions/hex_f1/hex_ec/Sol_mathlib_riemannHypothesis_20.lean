-- Prove2me | solution 20 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:10.676428+00:00
-- url     : https://prove2.me/submissions/fe9afc80-b4a4-4f3a-8634-42f6048d18e2

import Mathlib
import Theorems.hex_b4.hex_13.Thm_MasulloRH_finite_square_prime_energy_cap
import Theorems.hex_d9.hex_32.Thm_MasulloRH_riemannHypothesis_iff_square_sampled_prime_energy

theorem solution : RiemannHypothesis :=
  by
  obtain ⟨-, h2, -⟩ := MasulloRH.riemannHypothesis_iff_square_sampled_prime_energy
  exact h2.mpr (fun N => MasulloRH.finite_square_prime_energy_cap N)
