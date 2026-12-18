-- Prove2me | Theorems.hex_39.hex_c2.Thm_ConstTimeSurgeryHGP_proposition_8
-- name    : ConstTimeSurgeryHGP.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:25.760123+00:00
-- url     : https://prove2.me/theorems/39c2e3e6-f2be-574c-a14f-a3a8ea411406
-- title:
--   Proposition 8: horizontal toric logicals of $\operatorname{cone}(f[i])$ have distance $\ge d$
-- statement:
--   Appendix B toric setting: $C'_\bullet$ is $M$ copies of the cyclic repetition complex of length $d$, $D_\bullet$ the cyclic repetition complex of length $d$, and $g:G_\bullet\to C'_\bullet$ a three-term gadget measuring $((b\otimes\mathbf 1_d)\otimes e_l,0)$, $b\in\mathbb F_2^M$, that satisfies gadget conditions 2, 3 (for $L=b\otimes\mathbf 1_d$) and 4 and condition (B15) for $\{b\}^\perp$. Let $f=g\otimes\mathrm{id}_D$. For every $m\in[M]$ and $h\in[d]$, every degree-1 chain $z$ of $\operatorname{cone}(f)$ homologous to
--
--   $$
--   \bar Z^{\mathrm h,\mathrm{cone}}_m=(0,0,0,(e_m\otimes e_h)\otimes\mathbf 1_{D_1})\in(G_0\otimes D_0,\,G_{-1}\otimes D_1,\,C'_1\otimes D_0,\,C'_0\otimes D_1)
--   $$
--
--   has Hamming weight $|z|\ge d$.
--
--   Together with Proposition 9 this bounds the $Z$-distance of each toric deformed code.
--
--   **Formalization Note** The paper writes the all-ones word of $D_1$ as $d$; here it is `repBitVec fun _ => 1`. "Has distance at least $d$" for a homology class is read as: every representative has weight at least $d$. The statement holds for every $d\ge0$. As noted with the toric definitions, (B15) for a single $b$ can hold only when $b$ is $0$ or a unit vector of $\mathbb F_2^M$; for other $b$ the hypotheses are unsatisfiable, exactly as printed in the paper.
--
--   Differences from the source:
--   - reading: "Logicals $\bar Z^{\mathrm h,\mathrm{cone}}_m\in H_1(\operatorname{cone}(f[i]))$ must have distance at least $d$" → every degree-1 chain homologous to $\bar Z^{\mathrm h,\mathrm{cone}}_m$ has weight at least $d$; reason: the proof bounds the weight of every representative.
--   - reading: the vector $d$ in $(e_m\otimes e_h)\otimes d$ → the all-ones word $\mathbf 1_{D_1}$; reason: notation clash with the distance $d$; (B2) defines $d=\mathbf 1_d\in\ker\partial_D$.
--   - reading: $g[i]^{-1}_1$ in (B15) → the transpose $g[i]_1^{\top}$; reason: its use in the coboundary matrix (B19) and in (B25).
--   - generalization: gadget conditions 2-5 → conditions 2-4; reason: the size bound plays no role in the distance.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Proposition 8, p. 27; setting eqs. (B14)-(B16), (B19), pp. 26-27

import Mathlib
import Definitions.hex_7c.hex_36.Def_ConstTimeSurgeryHGP_Toric

namespace ConstTimeSurgeryHGP

/-- Proposition 8 (arXiv:2603.02157v1, p. 27): in the toric setting of Appendix B (`M` toric
codes of distance `d`, a gadget `g : G• → C′•` measuring `((b ⊗ 1_d) ⊗ e_l, 0)` with gadget
conditions 2-4 and (B15)), every degree-1 chain of `cone(f) = cone(g ⊗ id_D)` homologous to
`Z̄^{h,cone}_m = (0, 0, 0, (e_m ⊗ e_h) ⊗ 1_{D_1})` has Hamming weight at least `d`. -/
theorem proposition_8 {M d : ℕ} (b : Fin M → ZMod 2) {G : BasedComplex}
    (g : ChainMap G (toricCopies M d)) (w : ℕ) (hg : IsToricGadget g b w)
    (hB15 : CondB15 g (orthSubspace fun _ : Fin 1 => b)) (m : Fin M) (h : Fin d)
    (z : (cone (g.tensorId (cycComplex d))).Cell → ZMod 2)
    (hz : (cone (g.tensorId (cycComplex d))).IsBoundary 1
      (z + inclVec (g.tensorId (cycComplex d))
        (tensorVec (checkVec (Pi.single (m, h) 1)) (repBitVec fun _ => 1)))) :
    d ≤ wt z := by sorry

end ConstTimeSurgeryHGP
