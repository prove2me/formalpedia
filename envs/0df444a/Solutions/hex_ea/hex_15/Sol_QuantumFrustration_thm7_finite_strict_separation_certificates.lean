-- Prove2me | solution 1 for QuantumFrustration.thm7_finite_strict_separation_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:36:59.776566+00:00
-- url     : https://prove2.me/submissions/05d3d188-ff95-4fc5-9e9e-a06e65296bfd

import Definitions.hex_4a.hex_fc.Def_QuantumFrustrationCore_9S9R8C

open QuantumFrustration QuantumFrustration.ZEis QuantumFrustration.ZCyc8

theorem solution :
    -- K_{3,3}: 1 < 3 - sqrt(3)  <=>  sqrt(3) < 2  <=>  3 < 4
    (3 < 4) ∧
    -- K_4 - e: 3 - sqrt(5) < 1  <=>  2 < sqrt(5)  <=>  4 < 5
    (4 < 5) ∧
    -- K_5 - e: (9 - sqrt(33))/2 < 2  <=>  5 < sqrt(33)  <=>  25 < 33
    (25 < 33) ∧
    -- K_{2,2,2}: 2 < 4 - sqrt(2)  <=>  sqrt(2) < 2  <=>  2 < 4
    (2 < 4) ∧
    -- Prism: 1 < (5 - sqrt(5))/2  <=>  sqrt(5) < 3  <=>  5 < 9
    (5 < 9) := by
  decide
