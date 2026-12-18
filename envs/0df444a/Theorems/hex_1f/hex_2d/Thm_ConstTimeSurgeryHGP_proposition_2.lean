-- Prove2me | Theorems.hex_1f.hex_2d.Thm_ConstTimeSurgeryHGP_proposition_2
-- name    : ConstTimeSurgeryHGP.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:35.363597+00:00
-- url     : https://prove2.me/theorems/1f2d473e-c7a6-5b51-aff6-610bb1a331d9
-- title:
--   Proposition 2: homology of the compacted 1D cone $\operatorname{cone}(\bar g)$
-- statement:
--   Let $C_\bullet=C_1\xrightarrow{\partial_C}C_0$ be a two-term complex, $c_1,\dots,c_t\in\ker\partial_C$ linearly independent, and for each $i\in[t]$ let $g[i]:G[i]_\bullet\to C_\bullet$ be a chain map from a three-term complex satisfying gadget conditions 2 and 3 for $L=c_i$. Let $\bar g=\sum_{i\in[t]}g'[i]:\bigoplus_{i\in[t]}G[i]_\bullet\to C_\bullet$. Then the maps induced by the inclusion $C_\bullet\subseteq\operatorname{cone}(\bar g)$ satisfy
--
--   $$
--   H_0(C_\bullet)\xrightarrow{\ \cong\ }H_0(\operatorname{cone}(\bar g)),\qquad H_1(C_\bullet)\twoheadrightarrow H_1(\operatorname{cone}(\bar g))\ \text{with kernel}\ \operatorname{span}\{c_1,\dots,c_t\},
--   $$
--
--   so that $H_1(\operatorname{cone}(\bar g))\cong H_1(C_\bullet)/\operatorname{span}\{\{c_1\},\dots,\{c_t\}\}$ (61).
--
--   Attaching all gadgets at once therefore measures exactly the span of the chosen codewords; this is the logical content of the compacted code.
--
--   **Formalization Note** The kernel clause reads: a $1$-cycle $x$ of $C_\bullet$ becomes a boundary in $\operatorname{cone}(\bar g)$ iff $x+\sum_i s_ic_i$ is a boundary of $C_\bullet$ for some coefficients $s_i\in\mathbb F_2$.
--
--   Differences from the source:
--   - reading: $H_0(\operatorname{cone}(\bar g))\cong H_0(C_\bullet)$, $H_1(\operatorname{cone}(\bar g))\cong H_1(C_\bullet)/\operatorname{span}\{\{c_i\}\}$ → the inclusion-induced maps are bijective, resp. surjective with kernel $\operatorname{span}\{c_1,\dots,c_t\}$; reason: these are the maps of Proposition 1's proof, applied iteratively.
--   - generalization: gadgets from Lemma 1 (conditions 1-5) → only conditions 2 and 3; reason: the proof (Proposition 1 iterated) uses only these; gadgets satisfying 1-5 satisfy them.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 2 (eq. (61)), p. 13; setting eqs. (55)-(60), pp. 12-13

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP

/-- Proposition 2 (arXiv:2603.02157v1, p. 13): for linearly independent `c_1, …, c_t ∈ ker ∂_C`
and three-term gadgets `g[i] : G[i]• → C•` with gadget conditions 2 and 3 for `L = c_i`, the
inclusion `C• ⊆ cone(ḡ)`, `ḡ = Σ_i g′[i]`, induces `H_0(C•) ≅ H_0(cone(ḡ))` and a surjection
`H_1(C•) → H_1(cone(ḡ))` with kernel `span{c_1, …, c_t}`. -/
theorem proposition_2 {C : BasedComplex} (hC : IsTwoTerm C) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (hG : ∀ i, IsThreeTerm (G i)) (h2 : ∀ i, GadgetCond2 (G i))
    (h3 : ∀ i, GadgetCond3 (g i) (c i)) :
    (InclHomologySurjective (sumMap g) 0 ∧
        InclHomologyKernel (sumMap g) 0 (fun x => C.IsBoundary 0 x)) ∧
      (InclHomologySurjective (sumMap g) 1 ∧
        InclHomologyKernel (sumMap g) 1
          (fun x => ∃ s : Fin t → ZMod 2, C.IsBoundary 1 (x + ∑ i, s i • c i))) := by sorry

end ConstTimeSurgeryHGP
