-- Prove2me | Theorems.hex_19.hex_74.Thm_APSCounting893_Main_uniform_circuit_coefficient_natural_nodes
-- name    : APSCounting893.Main.uniform_circuit_coefficient_natural_nodes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:16:33.277141+00:00
-- url     : https://prove2.me/theorems/19746cc2-a7f9-589d-8597-62427dce1975
-- title:
--   Actual circuit coefficients as positive rational nodes in one natural-number CH oracle
-- statement:
--   There is one total natural-number oracle $F$, at one fixed counting level, with uniform exponential representation heights and positive rational-node denominators:
--   $$\operatorname{Bits}(F)\in C_{18765}P.$$
--   For every valid rational division-free circuit $C$, output $o$ and exponent vector $e$, under the recorded input-dimension bound, put
--   $$q=\operatorname{frame}(\operatorname{encode}(C)\,\Vert\,\operatorname{bits}(\operatorname{wire}(C,o)))\,\Vert\,\operatorname{encode}(e).$$
--   The actual coefficient is the rational value of that node:
--   $$v_F(q)=[X^e]C_o.$$
--
--   The oracle stores numerator magnitude, sign parity and positive denominator in the common rational-node format. It supplies the original circuit coefficient data required by the homogeneous resultant evaluator, using ordinary total bit-language semantics and no coefficient oracle assumption.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 3.4, printed p. 15 (PDF p. 15), coefficient-bit access for implicit circuit coefficient tables; Theorem 6.4, printed pp. 25–26, the original coefficient source for resultant computation. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The common magnitude/sign/denominator node encoding is a representation conversion of the proved circuit coefficient reader.

import Definitions.hex_eb.hex_96.Def_APSCounting893_Main_CoefficientSourceData
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_circuit_coefficient_natural_nodes :
    ∃ (F : Word → ℕ) (c d : ℕ),
      AtCHLevel 18765 (NaturalBitLanguage F) ∧
      (∀ z,(F z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive F ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (o : Fin C.outputs.length) (e : Fin n →₀ ℕ),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _=>False | _=>True) →
        n ≤ (C.encode++(C.outputs[o]).bits).length →
        rationalNodeValue F (frame (C.encode++(C.outputs[o]).bits)++
          encodeList encodeNat (List.ofFn (fun i=>e i)))=
          (circuitPolynomials .rational C o).coeff e := by sorry
