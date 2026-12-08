-- Prove2me | Theorems.hex_48.hex_26.Thm_TCS500_Atlas_TCS6532
-- name    : TCS500.Atlas.TCS6532
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:28.583181+00:00
-- url     : https://prove2.me/theorems/48264843-9b73-5949-bea0-0e00e16780ba
-- title:
--   Strictness of the polynomial hierarchy (TCS-6532)
-- statement:
--   For every integer $k\ge0$, is $\Sigma_k^{\mathrm{P}}\subsetneq\Sigma_{k+1}^{\mathrm{P}}$? In other words, must each additional fixed block of polynomially bounded alternating Boolean quantifiers enable a decision language that cannot be expressed with k blocks? The classes are the uniform, unrelativized classes defined below.
--
--   Use the [polynomial hierarchy](https://vaclavrozhon.github.io/atlas/definitions.html#polynomial-hierarchy) with $k$ fixed for the whole language. Each block chooses a string of exactly $p(|x|)=a(|x|+1)^b$ bits for fixed integers $a\ge1,b\ge0$. Unused witness bits may be ignored. Encode the predicate's tuple by concatenating $1^{|s|}0s$ for each of its $k+1$ components. The deterministic bit machine rejects malformed tuples and halts in time polynomial in their full encoded length.
--
--   The inclusion $\Sigma_k^{\mathrm P}\subseteq\Sigma_{k+1}^{\mathrm P}$ holds by adding an unused block. Strictness asks for a language in the difference at each $k$. That language may depend on $k$.
--
--   Give a complete Lean-checked proof of strict containment for every nonnegative integer k, or prove that $\Sigma_k^{\mathrm{P}}=\Sigma_{k+1}^{\mathrm{P}}$ for some fixed nonnegative integer k. The negative answer is exactly the logical negation, since the inclusions are unconditional. Equality at one adjacent pair collapses all higher finite levels. A separation of finitely many initial levels, an oracle separation, or a collapse conditional on an unproved hypothesis is insufficient to settle the displayed all-level assertion. No concrete finite input is required as a witness to a class equality or separation.
-- source:
--   TCS-6532, Strictness of the polynomial hierarchy, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6532. Avi Wigderson Mathematics and Computation, 6 August 2019 edition, Section 4.1, pp. 37–38 (fixed quantifier blocks and the strictness conjecture), and Section 5.2 (nonuniform circuits and their implications). https://www.math.ias.edu/files/Book-online-Aug0619.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Computation.lean (AtlasA.TCS6532).

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations

theorem TCS500.Atlas.TCS6532 :
    AtlasA.TCS6532 := by sorry
