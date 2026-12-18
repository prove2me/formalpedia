-- Prove2me | Theorems.hex_35.hex_e0.Thm_ProperEqExtensive_PPADRed_code_inj
-- name    : ProperEqExtensive.PPADRed.code_inj
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:56:48.805826+00:00
-- url     : https://prove2.me/theorems/35e04a5a-a190-51c2-818a-513d15169880
-- title:
--   The code of a PPAD instance determines the dimension and the circuit
-- statement:
--   The binary code $\langle N\rangle\langle C\rangle$ of a PPAD instance (dimension $N$ in binary followed by the code of the arithmetic circuit $C$: number of inputs, list of gates, list of outputs) is uniquely decodable: if
--
--   $$
--   \langle N\rangle\langle C\rangle = \langle N'\rangle\langle C'\rangle
--   $$
--
--   then $N = N'$ and $C = C'$.
--
--   This is used to identify the instance produced by a reduction with the instance a PPAD solution refers to.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.8, p. 6 (PDF p. 8): codes of PPAD instances

import Mathlib
import Definitions.hex_0f.hex_81.Def_ProperEqExtensive_PPADRed

namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

theorem code_inj (N N' : ℕ) (C C' : Circuit)
    (h : encNat N ++ encCircuit C = encNat N' ++ encCircuit C') : N = N' ∧ C = C' := by sorry

end ProperEqExtensive.PPADRed
