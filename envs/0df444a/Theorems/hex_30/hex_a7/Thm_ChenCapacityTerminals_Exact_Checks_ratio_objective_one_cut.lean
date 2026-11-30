-- Prove2me | Theorems.hex_30.hex_a7.Thm_ChenCapacityTerminals_Exact_Checks_ratio_objective_one_cut
-- name    : ChenCapacityTerminals.Exact.Checks.ratio_objective_one_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:55:13.335132+00:00
-- url     : https://prove2.me/theorems/30a7ebc0-a50e-5dc5-925a-dc48b1cf5182
-- title:
--   One $r$–$z$ cut minimizes $qf(Y)-pb(Y)$: scale arcs by $q$ and add $v\to z$ of capacity $p\,b(v)$
-- statement:
--   This is the network behind the ratio check of Appendix C of the source: "For a candidate ratio $p/q$, one integer cut minimizes $qf(Y)-pb(Y)$." It is the same supersink device as the conditioning test of Section 4 ("Attach a supersink and add an arc of capacity $\eta_d b(v)$ from each nonroot $v$ to it").
--
--   Let $G$ be a valid network with vertex set $V$, cut function $f$, root $r$ and vertex masses $b$. Let $p,q$ be reals and let $z\notin V$ be fresh. Form $H$ from $G$ by:
--   - multiplying every arc capacity by $q$;
--   - adding, for each nonroot $v\in V\setminus\{r\}$, an arc $v\to z$ of capacity $p\,b(v)$.
--
--   Then:
--   1. for every $Y\subseteq V\setminus\{r\}$,
--   $$
--   f_H\bigl(Y\cup\{z\}\bigr)=q\,f(Y)-p\,b(Y)+p\,b(V\setminus\{r\}) ;
--   $$
--   2. if $X$ is a minimum $r$–$z$ sink side of $H$, then $X\setminus\{z\}\subseteq V\setminus\{r\}$, and it minimizes $qf(Y)-pb(Y)$ over all $Y\subseteq V\setminus\{r\}$ (including $Y=\emptyset$).
--
--   So a single $r$–$z$ cut computation decides the sign of $\min_Y\bigl(qf(Y)-pb(Y)\bigr)$, which `ChenCapacityTerminals.Exact.Checks.ratio_certificate` turns into a comparison of $p/q$ with the minimum ratio $f(Y)/b(Y)$.
--
--   **Formalization Note.** $H$ is written explicitly as a `Network` with the scaled arc list of $G$ followed by the supersink arcs. Optimality in $H$ is `OptimalPair H r z X`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix C 'Computational checks' (p. 16): 'For a candidate ratio p/q, one integer cut minimizes qf(Y) - pb(Y)'; supersink construction as in Section 4 after Corollary 4.1 ('Attach a supersink and add an arc of capacity eta_d b(v) from each nonroot v to it').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Checks

theorem ratio_objective_one_cut (G : Network) (hV : G.Valid) (r z : ℕ) (hz : z ∉ G.vertices) (b : ℕ → ℕ) (p q : ℝ) :
    -- scale every arc by q and add an arc of capacity p b(v) from each nonroot v to a fresh z
    let H : Network := ⟨insert z G.vertices,
      G.arcs.map (fun e => ⟨e.tail, e.head, q * e.capacity⟩) ++
        (G.vertices \ {r}).toList.map fun v => ⟨v, z, p * b v⟩⟩
    -- then each shore Y ∪ {z} costs q f(Y) - p b(Y) plus the constant p b(V \ {r}) ...
    (∀ Y ⊆ G.vertices \ {r}, cut H (insert z Y) =
      q * cut G Y - p * mass b Y + p * mass b (G.vertices \ {r})) ∧
    -- ... so one minimum r--z cut of H, with z removed, minimizes q f(Y) - p b(Y)
    (∀ X, OptimalPair H r z X → X.erase z ⊆ G.vertices \ {r} ∧
      ∀ Y ⊆ G.vertices \ {r}, q * cut G (X.erase z) - p * mass b (X.erase z) ≤
        q * cut G Y - p * mass b Y) := by sorry

end ChenCapacityTerminals.Exact.Checks
