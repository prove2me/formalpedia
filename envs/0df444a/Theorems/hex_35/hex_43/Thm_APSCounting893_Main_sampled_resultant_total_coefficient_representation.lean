-- Prove2me | Theorems.hex_35.hex_43.Thm_APSCounting893_Main_sampled_resultant_total_coefficient_representation
-- name    : APSCounting893.Main.sampled_resultant_total_coefficient_representation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:53:36.29794+00:00
-- url     : https://prove2.me/theorems/35439625-9de6-5ca7-98ba-aa61154e9f57
-- title:
--   Total actual sampled resultant coefficient representations with exponent-independent heights
-- statement:
--   There are a total natural-number oracle $G$, an ordinary polynomial-time node-address function $S$, and uniform constants such that $\operatorname{Bits}(G)\in C_{497866}P$, all its rational-node denominators are positive, and its representation heights are singly exponential.
--
--   Construct a total four-variable coefficient representation $\rho(x,e)$ by reading the packed coefficient node with radix $B(x)=2^{32(|x|+1)^2}+1$ when all $e_i<B(x)$, and returning $(0,1)$ otherwise. Then every denominator is positive, and for every reduced circuit $I$, integer sample tuple $\theta$ and exponent vector $e$,
--   $$[\epsilon^{e_0}w^{e_1}t^{e_2}T^{e_3}]R_{I,\theta}=\frac{\rho(\operatorname{encodeSample}(I,\theta),e)_1}{\rho(\operatorname{encodeSample}(I,\theta),e)_2}.$$
--   There is one polynomial $p$ such that, for every binary word $x$ and every exponent vector $e$,
--   $$\operatorname{bitlen}|\rho(x,e)_1|,\ \operatorname{bitlen}\rho(x,e)_2\le2^{p(|x|)}.$$
--
--   The bound is independent of the length of the exponent query. The explicit representation constructor and the fixed-level natural-number oracle are supplied together for subsequent coefficient-language and valid-input arguments.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 6.3 and Theorem 6.4, printed pp. 25–26: positive rational coefficient representations and their uniform singly exponential bit-length bounds; degree bound (6.3), printed p. 24. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_11.hex_03.Def_APSCounting893_Main_PackedCoefficientRepresentations
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.sampled_resultant_total_coefficient_representation :
    ∃ (G : Word → ℕ) (node : Word → Word) (c d C D : ℕ),
      AtCHLevel 497866 (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound c d z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      ComputableTidilyInPolyTime node encBits encBits ∧
      let rho:=packedCoefficientRepresentation G node sampledResultantCoefficientRadix
      (∀ (x : Word) (e : Fin 4 →₀ ℕ),0<(rho x e).2) ∧
      (∀ (I : ReducedCircuit) (theta : SampleTuple I) (e : Fin 4 →₀ ℕ),
        (sampledResultant I theta).coeff e=
          ((rho (encodeSample I theta) e).1 : ℂ)/((rho (encodeSample I theta) e).2 : ℂ)) ∧
      (∀ (x : Word) (e : Fin 4 →₀ ℕ),
        (rho x e).1.natAbs.bits.length ≤ 2^polyBound C D x.length ∧
        (rho x e).2.bits.length ≤ 2^polyBound C D x.length) := by sorry
