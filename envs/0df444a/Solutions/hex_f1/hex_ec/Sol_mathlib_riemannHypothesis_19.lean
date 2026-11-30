-- Prove2me | solution 19 for mathlib_riemannHypothesis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:26:09.625789+00:00
-- url     : https://prove2.me/submissions/022d9b46-e15d-4151-8dcc-e92c35e48196

import Mathlib
import Theorems.hex_1e.hex_47.Thm_MasulloRH_cofinal_approximate_prime_mass_certificates
import Theorems.hex_29.hex_92.Thm_MasulloRH_riemannHypothesis_iff_cofinal_approximate_prime_mass_certificates

theorem solution : RiemannHypothesis :=
  Iff.mpr MasulloRH.riemannHypothesis_iff_cofinal_approximate_prime_mass_certificates
    MasulloRH.cofinal_approximate_prime_mass_certificates
