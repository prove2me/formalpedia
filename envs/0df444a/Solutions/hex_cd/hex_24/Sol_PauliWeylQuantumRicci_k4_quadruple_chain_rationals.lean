-- Prove2me | solution 1 for PauliWeylQuantumRicci.k4_quadruple_chain_rationals
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:15:54.045847+00:00
-- url     : https://prove2.me/submissions/d35f1a7f-488a-4042-92bf-d82ec95555bd

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution :
    3 * 3 < 10 ∧
    10 * 17 < 58 * 3 ∧
    58 < 4 * 17 := by
  omega
