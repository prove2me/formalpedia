-- Prove2me | Theorems.hex_44.hex_ce.Thm_TCS500_Atlas_TCS0015
-- name    : TCS500.Atlas.TCS0015
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:27.698512+00:00
-- url     : https://prove2.me/theorems/44ce84d2-bf9f-5545-9570-e93fd40af223
-- title:
--   Superlinear Boolean circuit lower bounds (TCS-0015)
-- statement:
--   Does there exist one total, length-preserving, deterministic polynomial-time function
--
--
--   $$
--   F:\{0,1\}^{*}\longrightarrow\{0,1\}^{*},\qquad |F(x)|=|x|,
--   $$
--
--
--   whose unrestricted Boolean circuit complexity is not linear? Precisely, writing $F_n:\{0,1\}^{n}\to\{0,1\}^{n}$ for its restriction to inputs of length $n$, the requested lower bound is
--
--
--   $$
--   \forall C>0\ \forall n_0\ge1\ \exists n\ge n_0:\quad \operatorname{CC}_{B_2}(F_n)>Cn.
--   $$
--
--
--   Here $C$ is real and $n_0,n$ are integers. The same uniform algorithm computes all $n$ outputs of $F_n$ at every length. The lower bound need only exceed every fixed linear bound at arbitrarily large lengths.
--
--   Length preservation requires exactly $n$ output bits on an $n$-bit input, including the empty output on the empty input. Use the [uniform bit model](https://vaclavrozhon.github.io/atlas/definitions.html#bit-model). One deterministic multitape machine computes $F(x)$ within $a(|x|+1)^d$ steps for a fixed real $a\ge1$ and integer $d\ge1$, including the time to write the output.
--
--   Use the [Boolean circuit convention](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits) with the full $B_2$ basis and free constants. The circuit has $n$ inputs and $n$ ordered output wires, with unrestricted fan-out, sharing and depth. All outputs are computed jointly; an output may directly select an input or constant. Each operation gate, including a unary gate, costs one.
--
--   The circuit computes $F_n$ exactly if its ordered output vector equals $F_n(x)$ for every $x\in\{0,1\}^{n}$. The number $\operatorname{CC}_{B_2}(F_n)$ is the minimum gate count of any such circuit. Competing circuits are nonuniform: the choice at each length is independent, and no algorithm is required to construct their descriptions. In contrast, the polynomial-time algorithm for $F$ must work uniformly at all lengths. This distinction is part of the target.
--
--   The statement $\operatorname{CC}_{B_2}(F_n)=O(n)$ means that there exist constants $C>0$ and $n_0\ge1$ such that $\operatorname{CC}_{B_2}(F_n)\le Cn$ for every integer $n\ge n_0$. The displayed target is its exact negation. It does not require $\operatorname{CC}_{B_2}(F_n)/n$ to tend to infinity at every sufficiently large length. The function, its program and its running-time polynomial are chosen before all the lower-bound quantifiers.
--
--   The source uses AND, OR and NOT gates and leaves “explicit” broad. Every full-basis gate has a constant-size AND/OR/NOT implementation, and those gates are already allowed in $B_2$. Thus changing between these two fixed bases changes minimum size by at most a constant factor and preserves the not-$O(n)$ target. The polynomial-time explicitness convention is the previously recorded specialization of the source; it is not claimed to be equivalent to every possible meaning of “explicit.” No linearity or other algebraic restriction is imposed on $F$.
--
--   Give a complete Lean-checked proof or refutation of the stated existence claim. A positive answer must specify one total length-preserving function, prove that one uniform deterministic algorithm computes it in polynomial time, and prove the displayed lower bound against every circuit in the full model. A negative answer must show that every such polynomial-time function has $O(n)$-size nonuniform circuits, allowing the constant and starting length to depend on the function. A fixed constant-factor lower bound does not establish the target. Nor does a lower bound only for formulas, monotone circuits, XOR-only circuits or a fixed depth bound without a proof extending it to unrestricted circuits. The claim is unconditional, and an oracle-relative or conditional separation alone does not settle it. All complexity and quantifier requirements are exact; no numerical acceptance tolerance applies.
-- source:
--   TCS-0015, Superlinear Boolean circuit lower bounds, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0015. Avi Wigderson Mathematics and Computation, 27 March draft, §5.2, Definition 5.1 and Open Problem 5.8, printed pages 63–66; this card fixes polynomial-time explicitness https://www.math.ias.edu/files/mathandcomp.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Circuits.lean (AtlasA.TCS0015).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS0015 :
    AtlasA.TCS0015 := by sorry
