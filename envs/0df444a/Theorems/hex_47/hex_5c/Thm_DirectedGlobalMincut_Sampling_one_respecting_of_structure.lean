-- Prove2me | Theorems.hex_47.hex_5c.Thm_DirectedGlobalMincut_Sampling_one_respecting_of_structure
-- name    : DirectedGlobalMincut.Sampling.one_respecting_of_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:18:45.820567+00:00
-- url     : https://prove2.me/theorems/475c12f3-9854-4099-982c-52f8733bbb7f
-- title:
--   A parent-closed part of the subtree below $e$ containing $\mathrm{head}(e)$ is 1-respected at $e$
-- statement:
--   Parent-closed parts of a subtree are exactly the cuts 1-respected there (converse direction).
--
--   Let $T$ be a spanning $r$-arborescence of $G$, let $e\in T$ be a tree arc, and let $S\subseteq V$ satisfy
--
--   1. $\mathrm{head}(e)\in S$;
--   2. every $x\in S$ is a $T$-descendant of $\mathrm{head}(e)$;
--   3. for every tree arc $a\ne e$ with $\mathrm{head}(a)\in S$, also $\mathrm{tail}(a)\in S$.
--
--   Then $S$ is a rooted cut ($S\ne\emptyset$, $r\notin S$), and $e$ is the only tree arc entering it:
--
--   $$T\cap\delta^-(S)=\{e\}.$$
--
--   Together with the forward direction (`one_respecting_structure`), this characterizes the rooted cuts that $T$ 1-respects at $e$. So the minimum rooted cut 1-respected by $T$ is the minimum, over tree arcs $e$, of the minimum-weight parent-closed subset of the subtree below $e$ containing $\mathrm{head}(e)$. This is the search space of the cut-recovery step (Theorem 2.1).
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, p. 2: '1-respects a rooted cut S if |T cap delta^-(S)| = 1' and Theorem 2.1 (Cut recovery, [CLN+22, Theorem 2.7]); converse of the structure of 1-respected cuts used by cut recovery; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem one_respecting_of_structure {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (e : Fin m) (heT : e ∈ T) (S : Finset (Fin n)) (heS : G.head e ∈ S)
    (hsub : ∀ x ∈ S, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y)
      (G.head e) x)
    (hcl : ∀ a ∈ T, a ≠ e → G.head a ∈ S → G.tail a ∈ S) :
    IsRootedCut r S ∧ T ∩ G.enteringArcs S = {e} := by sorry

end DirectedGlobalMincut.Sampling
