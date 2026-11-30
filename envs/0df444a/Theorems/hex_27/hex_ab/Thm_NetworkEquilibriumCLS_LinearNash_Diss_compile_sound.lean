-- Prove2me | Theorems.hex_27.hex_ab.Thm_NetworkEquilibriumCLS_LinearNash_Diss_compile_sound
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.compile_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:03.062051+00:00
-- url     : https://prove2.me/theorems/27ab2c82-f41c-4afa-b50f-22f1536d4c61
-- title:
--   Local max-cuts of a compiled biased network are robust optima of its core
-- statement:
--   Let $H$ be a well-formed biased network (`BNet.WF`): at least two core vertices; core edges inside the core and without loops; every gadget reads core vertices $\ge 1$, its gates read earlier wires, and its outputs bias core vertices $\ge 2$. Let $b$ be a colouring of the compiled Max-Cut instance $\mathrm{compile}(H)$ (`BNet.compileW`) that is a local maximum of the cut under single-vertex flips.
--
--   Then the restriction of $b$ to the core is a robust biased optimum of $H$ (`BNet.RobustOpt`). That is:
--
--   1. $T$ and $F$ get different colours;
--   2. every gadget gate vertex has the colour of $T$ exactly when its NOR value (computed on blackness, i.e. agreement with $T$) is true;
--   3. consequently, every core vertex $v\ge 2$ satisfies the happiness inequality with the ideal biases, up to the look weight $\Lambda_v$.
--
--   This is the Max-Cut instance of Tscheuschner's Constituting Theorem 3.3.1(ii). A gadget $G_f$ that looks at some nodes and biases others can be realised by NOR nodes whose edge weights decrease geometrically (factor $4$) along the gate order. Each gate node is then dominated by its three equal-weight edges (to its two inputs and to $T$), so in every local optimum it carries the correct NOR value.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), Constituting Theorem 3.3.1(ii) (printed p.24, PDF p.34) and the NOR nodes of Section 3.3; the T–F edge of Type 1 (p.99)

import Mathlib
import Definitions.hex_8b.hex_95.Def_NetworkEquilibriumCLS_LinearNash_DissBNet
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

theorem NetworkEquilibriumCLS.LinearNash.Diss.compile_sound (H : NetworkEquilibriumCLS.LinearNash.Diss.BNet)
    (hH : H.WF) (b : Fin H.size → Bool) (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut H.compileW b) :
    H.RobustOpt (H.restrict b) := by sorry
