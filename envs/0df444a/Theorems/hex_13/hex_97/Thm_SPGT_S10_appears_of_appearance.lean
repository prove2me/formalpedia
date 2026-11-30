-- Prove2me | Theorems.hex_13.hex_97.Thm_SPGT_S10_appears_of_appearance
-- name    : SPGT.S10.appears_of_appearance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:30:46.306368+00:00
-- url     : https://prove2.me/theorems/1397154c-d315-5cf3-884b-3596d3791e65
-- title:
--   Six rungs arranged like $L(H)$ give an appearance of $K_4$
-- statement:
--   Let $G$ be a finite graph. Suppose that for every pair of distinct vertices $u\neq v$ of $K_4$ (vertex set $\{0,1,2,3\}$) we are given a path $R_{uv}$ of $G$ with $R_{vu}$ equal to $R_{uv}$ read backwards, such that:
--
--   1. each $R_{uv}$ is a nonempty induced path of $G$;
--   2. rungs of distinct edges $uv\neq wx$ of $K_4$ are vertex-disjoint;
--   3. there are no edges of $G$ between $R_{uv}$ and $R_{wx}$ when $\{u,v\}\cap\{w,x\}=\emptyset$;
--   4. for distinct $v,w\neq u$, the only edge between $R_{uv}$ and $R_{uw}$ joins their first vertices (the ends at $u$);
--   5. there is a map $\mathrm{col}:\{0,1,2,3\}\to\mathbb Z/2$ with $\mathrm{col}(u)+\mathrm{col}(v)\equiv |R_{uv}| \pmod 2$ for all $u\neq v$.
--
--   (This is exactly an appearance of $K_4$ in $G$ described by its rungs, CRST p. 75.) Then $K_4$ appears in $G$: there is a bipartite subdivision $H$ of $K_4$, whose branch between $u$ and $v$ has length $|R_{uv}|$, with $L(H)$ isomorphic to an induced subgraph of $G$. Moreover, if the appearance is nondegenerate, i.e. there is no cyclic ordering $a,b,c,d$ of the four vertices with $|R_{ab}|=|R_{bc}|=|R_{cd}|=|R_{da}|=1$, then $K_4$ has a nondegenerate appearance in $G$.
--
--   This lemma converts the concrete description of an appearance by six paths of $G$ into the abstract one (a subdivision $H$ and an induced embedding of $L(H)$), and is used whenever a proof exhibits an appearance of $K_4$ by naming its rungs, e.g. in CRST 10.2.
--
--   **Formalization Note.** The hypotheses are `SPGT.IsAppearance ⊤ G P` (Definitions `SPGT_LineGraph`) with $J=K_4$; the conclusions are `SPGT.AppearsK4 G` and `SPGT.AppearsK4Nondegenerate G` (Definitions `SPGT_Core`).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), Section 5, p. 75 (definition of appearance) and the proof of 10.2, p. 117.

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph

open StrongPerfectGraph.Main SPGT

namespace SPGT.S10

theorem appears_of_appearance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P : Fin 4 → Fin 4 → List V) (hP : IsAppearance (⊤ : SimpleGraph (Fin 4)) G P) :
    AppearsK4 G ∧ (¬ IsDegenerateApp (⊤ : SimpleGraph (Fin 4)) P → AppearsK4Nondegenerate G) := by
  sorry

end SPGT.S10
