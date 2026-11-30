-- Prove2me | Theorems.hex_0d.hex_a2.Thm_APSCounting893_Main_packed_coefficient_representation_bits
-- name    : APSCounting893.Main.packed_coefficient_representation_bits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:08:48.097853+00:00
-- url     : https://prove2.me/theorems/0da24eae-c237-5b85-9802-b58c02606424
-- title:
--   Exact coefficient bit language for the bounded packed-node representation
-- statement:
--   Let $G$ be any total natural-number oracle with $\operatorname{Bits}(G)\in C_jP$ and uniform singly exponential heights, and let $S$ be an ordinary polynomial-time rational-node address function. Form the total four-variable coefficient representation $\rho$ by reading the packed exponent node inside the radix box $B(x)=2^{32(|x|+1)^2}+1$ and returning $(0,1)$ outside it. Then its exact coefficient bit language satisfies
--   $$\operatorname{CoeffBits}(\rho)\in C_{j+17}P.$$
--
--   Queries explicitly delimit the input word before the four exponents, coefficient part and bit position. Noncanonical query words are rejected. Numerator signs are determined by the represented integer, so a zero magnitude has a false sign even if the node's sign slot is set. Outside the coordinate box, only the zeroth denominator bit is true. This establishes the language interface for the actual sampled-resultant coefficient representation.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 6.3 and Theorem 6.4, printed pp. 25–26, exact access to sign and numerator-magnitude and denominator bits of rational coefficient representations. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The fixed hierarchy increase is the explicit representation and query-encoding conversion.

import Definitions.hex_11.hex_03.Def_APSCounting893_Main_PackedCoefficientRepresentations
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.packed_coefficient_representation_bits (G : Word → ℕ) (node : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage G))
    (hHeight : ∀ z,(G z).bits.length ≤ 2^polyBound c d z.length)
    (hNode : ComputableTidilyInPolyTime node encBits encBits) :
    AtCHLevel (j+17)
      (CoefficientBitLanguage (packedCoefficientRepresentation G node sampledResultantCoefficientRadix)) := by sorry
