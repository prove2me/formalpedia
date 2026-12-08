-- Prove2me | Theorems.hex_43.hex_13.Thm_TCS500_Atlas_TCS7161
-- name    : TCS500.Atlas.TCS7161
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:38.218772+00:00
-- url     : https://prove2.me/theorems/431381ce-1648-5d5e-971a-310806af7e1b
-- title:
--   NEXP versus nonuniform \(\mathrm{TC}^{0}\) (TCS-7161)
-- statement:
--   Is there a language $L\in\mathrm{NEXP}$ outside nonuniform $\mathrm{TC}^{0}$? Such an $L$ must satisfy the following for all integers $d,k,C,n_0\ge1$: some $n\ge n_0$ has no circuit of depth at most $d$ and size at most $C(n+1)^k$ over AND, OR, NOT and majority that computes $L_n$ on all $n$-bit inputs.
--
--   Use uniform [NEXP](https://vaclavrozhon.github.io/atlas/definitions.html#exponential-time). Use a [Boolean circuit](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits) with $n$ input nodes, constants 0 and 1 available, and one designated output. AND and OR may have any positive fan-in; NOT has one input. A majority gate on m inputs outputs 1 when at least $\lceil m/2\rceil$ of them are 1, including a tie when m is even. Fan-out is unrestricted. Size is the number of operation gates plus wires. Repeated connections count individually, so their multiplicities cannot encode uncharged weights. Depth is the maximum number of operation gates on an input-to-output path. All circuits compute exactly on every input; no average-case correctness or randomness is allowed. $\mathrm{TC}^{0}$ consists of languages having one fixed depth bound and one polynomial size bound across all input lengths. The family may be nonuniform: no algorithm is required to construct its nth circuit. NEXP machines are uniform and have no oracle or advice. The formal quantifiers permit the lower bound to be witnessed at infinitely many input lengths, rather than requiring failure at every sufficiently large length.
--
--   A positive resolution proves that one language in NEXP has no polynomial-size constant-depth majority-circuit family, with depth and polynomial exponent both unrestricted constants. A negative resolution proves $\mathrm{NEXP}\subseteq \mathrm{TC}^{0}$. A bound ruling out only $n^{k}$ gates for one fixed k, or only one fixed circuit depth, does not by itself establish the displayed separation.
-- source:
--   TCS-7161, NEXP versus nonuniform \(\mathrm{TC}^{0}\), formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7161. Ryan Williams Non-Uniform ACC Circuit Lower Bounds, CCC 2011. Author’s conference PDF checked: Theorem 1.1 separates nondeterministic exponential time from polynomial-size ACC circuits; it does not separate TC⁰. https://doi.org/10.1109/CCC.2011.36. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS7161).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS7161 :
    AtlasA.TCS7161 := by sorry
