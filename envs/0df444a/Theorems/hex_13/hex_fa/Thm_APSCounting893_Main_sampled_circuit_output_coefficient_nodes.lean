-- Prove2me | Theorems.hex_13.hex_fa.Thm_APSCounting893_Main_sampled_circuit_output_coefficient_nodes
-- name    : APSCounting893.Main.sampled_circuit_output_coefficient_nodes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:41:15.82191+00:00
-- url     : https://prove2.me/theorems/13fa2172-3d45-47c4-9387-6d10d6889246
-- title:
--   Actual original output-polynomial coefficient nodes queried from sampled input words
-- statement:
--   There is one total positive rational-node oracle $F$ and one ordinary polynomial-time address function $S$ such that
--   $$\operatorname{Bits}(F)\in C_{18765}P,$$
--   with uniform exponential representation heights. For every reduced circuit $I$, integer sample tuple $\theta$, output index $k$ and nonnegative integer $t$, let $g$ be its gate count, put $B=2^{g+1}+2$ and write
--   $$e_i=\left\lfloor t/B^i\right\rfloor\bmod B.$$
--   On the actual sampled input word $x=\operatorname{encodeSample}(I,\theta)$, the designated node gives the actual original output-polynomial coefficient:
--   $$v_F(S(x,k,t))=[X^e]f_k.$$
--
--   The address machine decodes the original circuit and output wire, retains the exact circuit bytes, expands the packed exponent into its explicit finite vector, and constructs the input expected by the proved circuit coefficient reader. No original coefficient-table address function is assumed. The identity holds for every $t$, including packed indices longer than the original exponent box.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 3.4, printed p. 15, original circuit coefficient-bit access, and Sections 6.1–6.3, the implicit coefficient table for the actual sampled resultant inputs. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Packed base conversion is the same coefficient addressing used for the original implicit polynomial table.

import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.sampled_circuit_output_coefficient_nodes :
    ∃ (F : Word → ℕ) (c d : ℕ) (source : Word × (ℕ × ℕ) → Word),
      AtCHLevel 18765 (NaturalBitLanguage F) ∧
      (∀ z,(F z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive F ∧
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (I : ReducedCircuit) (theta : SampleTuple I) (k : Fin (I.n+1)) (t : ℕ),
        let B:=2^(I.C.gates.length+1)+2
        rationalNodeValue F (source (encodeSample I theta,(k.val,t)))=
          (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm k)).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin I.n=>t/B^i.val%B)) := by sorry
