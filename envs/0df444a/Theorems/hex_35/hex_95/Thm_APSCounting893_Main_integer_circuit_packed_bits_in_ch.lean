-- Prove2me | Theorems.hex_35.hex_95.Thm_APSCounting893_Main_integer_circuit_packed_bits_in_ch
-- name    : APSCounting893.Main.integer_circuit_packed_bits_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:17:50.968977+00:00
-- url     : https://prove2.me/theorems/3595fbb5-0855-5d10-b19e-b06c4e4b4bab
-- title:
--   Uniform binary access to signed Kronecker packed circuit outputs
-- statement:
--   Use the integral circuit evaluation and signed Kronecker packing of `APSCounting893_Main_KroneckerPackingData`. For each binary word $x$, let $X(x)$ be its packed output integer, with the total decoding conventions specified there. The bit language
--   $$\{\operatorname{frame}(x)\operatorname{encode}(q):\text{bit }q\text{ of }X(x)\text{ is }1\}$$
--   belongs to one fixed level of the Counting Hierarchy (level 984 in this implementation).
--
--   The level and finite oracle-machine witnesses are uniform over every word, circuit size, output wire and requested bit. On valid division-free rational circuits, packing is applied to the integral numerator obtained by clearing denominators gate by gate. The shifted radix blocks recover the signed coefficients. This supplies an explicit instance of the source's Kronecker-to-BitSLP step without expanding the circuit output or its packed integer.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15, gatewise rational denominator clearing and Kronecker reduction of coefficient-bit access to BitSLP in CH; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The fixed level 984 is an implementation bound obtained through the proved uniform short-residue-to-binary reconstruction theorem, not a level claimed by the paper.

import Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.integer_circuit_packed_bits_in_ch :
    AtCHLevel 984 (NaturalBitLanguage decodedPackedInteger) := by sorry
