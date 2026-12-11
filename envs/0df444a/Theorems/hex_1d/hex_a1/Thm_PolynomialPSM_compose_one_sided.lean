-- Prove2me | Theorems.hex_1d.hex_a1.Thm_PolynomialPSM_compose_one_sided
-- name    : PolynomialPSM.compose_one_sided
-- status  : Proved
-- author  : @Henry Yuen
-- created : 2026-12-10T20:10:54.335357+00:00
-- url     : https://prove2.me/theorems/1da184bc-b949-56f5-bf55-64ed30d95559
-- title:
--   Compose one-sided protocols and obtain perfect PSM
-- statement:
--   Assume one-sided private simultaneous protocols for all Boolean functions with errors at most $2^{-\ell}$ and one uniform polynomial bound in $n+\ell+1$ on both resources. Also assume the exact repair lemma at error $2^{-(4n+6)}$ in both output classes. Then every Boolean truth table has perfect PSM with communication and shared fair bits bounded by one uniform polynomial in its input length.
-- source:
--   Polynomial-size perfect private simultaneous messages from logarithmically many PIR servers, candidate draft, https://chatgpt.com/c/6b1ab08b-9b68-83ea-9904-55c107b85b97 , pp. 4–6, equation-free composition of the complement decoder and exact repair. Applebaum–Raykov, Theorem 2.4, https://eccc.weizmann.ac.il/report/2015/206/

import Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients

namespace PolynomialPSM

theorem compose_one_sided : HasOneSidedPSM → HasPerfectCompiler → HasPolynomialPSM := by sorry

end PolynomialPSM
