-- Prove2me | Theorems.hex_15.hex_5a.Thm_ConstTimeSurgeryHGP_proposition_5
-- name    : ConstTimeSurgeryHGP.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:23.669588+00:00
-- url     : https://prove2.me/theorems/155a0d20-29a0-5140-8c44-ec76877f2875
-- title:
--   Proposition 5: the compacted code has $d_1,d^1\ge d$ (fast surgery condition 1)
-- statement:
--   Let $C_\bullet=C_1\to C_0$ and $D_\bullet=D_1\to D_0$ be two-term complexes, so that $(C\otimes D)_\bullet$ is a hypergraph product code. Let $c_1,\dots,c_t\in\ker\partial_C$ be linearly independent and let $g[i]:G[i]_\bullet\to C_\bullet$ be three-term gadgets satisfying gadget conditions 1-4 for $L=c_i$ (with a common sparsity constant $w$). Put $A[i]_\bullet=(G[i]\otimes D)_\bullet$ and $f[i]=g[i]\otimes\mathrm{id}_D$, and let $\mathrm{CC}_\bullet=\operatorname{cone}(\sum_if'[i])$ be the compacted code. For every natural $d$ with $d\le d_1((C\otimes D)_\bullet)$ and $d\le d^1((C\otimes D)_\bullet)$,
--
--   $$
--   d_1(\mathrm{CC}_\bullet)\ge d\qquad\text{and}\qquad d^1(\mathrm{CC}_\bullet)\ge d .
--   $$
--
--   This is condition 1 of the fast surgery result (Lemma 2): the compacted code protects against space-like errors as well as the base code does.
--
--   **Formalization Note** $d_1((C\otimes D)_\bullet)$ and $d^1((C\otimes D)_\bullet)$ are the $Z$- and $X$-distances of the hypergraph product code, with value $\infty$ when there is no logical qubit.
--
--   Differences from the source:
--   - generalization: $d$ is the distance of the $[[n,k,d]]$ hypergraph product code → any natural $d$ with $d\le d_1((C\otimes D)_\bullet)$ and $d\le d^1((C\otimes D)_\bullet)$; reason: the code distance is $\min(d_1,d^1)$, which is such a $d$.
--   - generalization: gadgets from Lemma 1 (conditions 1-5) → conditions 1-4; reason: the size bound (condition 5) plays no role in the distance; gadgets satisfying 1-5 satisfy 1-4.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 5, p. 13 (proof eqs. (62)-(65)); Section III A, p. 10; Lemma 2 condition 1, p. 8

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

namespace ConstTimeSurgeryHGP

/-- Proposition 5 (arXiv:2603.02157v1, p. 13): for the lifted surgery data
`A[i]• = (G[i] ⊗ D)•`, `f[i] = g[i] ⊗ id_D` built from gadgets satisfying conditions 1-4 of
Lemma 1, the compacted code `CC• = cone(Σ_i f′[i])` has `d_1(CC•) ≥ d` and `d^1(CC•) ≥ d` for
every natural `d` bounded by the `Z`- and `X`-distances of the hypergraph product code. -/
theorem proposition_5 {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (w : ℕ) (hg : ∀ i, IsMeasurementGadget (g i) (c i) w)
    (d : ℕ) (hd1 : (d : ℕ∞) ≤ (tensor C D).sysDist 1)
    (hd2 : (d : ℕ∞) ≤ (tensor C D).cosysDist 1) :
    FastSurgeryCond1 (fun i => (g i).tensorId D) d := by sorry

end ConstTimeSurgeryHGP
