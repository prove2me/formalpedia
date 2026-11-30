-- Prove2me | Theorems.hex_43.hex_e3.Thm_SPGT_S13_lemma_11_1
-- name    : SPGT.S13.lemma_11_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:58:00.434419+00:00
-- url     : https://prove2.me/theorems/43e3af51-491b-5d27-8cae-42e3f9be747e
-- title:
--   CRST 11.1: a vertex reaching $b_0$ with neighbours only on the $A$-side is a left-star
-- statement:
--   Let $G$ be a Berge graph with no appearance of $K_4$. Let $S=(A,C,B)$ be a step-connected strip in $G$ and let $a_0\text{-}R_0\text{-}b_0$ be a banister. Suppose $v\in V(G)\setminus V(S)$ has a neighbour in $A\cup C$ and no neighbour in $B$, and that $P$ is a path in $G\setminus(V(S)\cup\{a_0\})$ from $v$ to $b_0$ such that there are no edges between the interior $P^*$ and $V(S)$. Then $v$ is a left-star, i.e. $v$ is complete to $A$ and anticomplete to $B\cup C$.
--
--   This lemma is a basic tool for classifying vertices outside a step-connected strip; it is used in 11.4, 11.5 and 12.1.
--
--   **Formalization Note.** The paper assumes only that there is no *nondegenerate* appearance of $K_4$; we assume there is no appearance of $K_4$ at all, which is what holds wherever the lemma is applied.
--
--   **Formalization Note.** Strips, steps, banisters, staircases, stars, vertex types and breakers are the mission-VI definitions `StrongPerfectGraph.OddPrism.*`; paths are induced paths listed as Lean lists, and an antipath is an induced path of the complement.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, Section 11, 11.1, p. 128

import Mathlib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker

namespace SPGT.S13

open StrongPerfectGraph.OddPrism

theorem lemma_11_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (A C B : Set V) (hS : IsStepConnected G A C B)
    (r₀ : List V) (hr₀ : IsBanister G A C B r₀) (a₀ b₀ : V)
    (ha₀ : r₀.head? = some a₀) (hb₀ : r₀.getLast? = some b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C) (hvAC : ∃ x ∈ A ∪ C, G.Adj v x) (hvB : ∀ x ∈ B, ¬ G.Adj v x)
    (P : List V) (hP : IsInducedPath G P) (hPv : P.head? = some v) (hPb : P.getLast? = some b₀)
    (hPout : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ≠ a₀)
    (hPint : ∀ x ∈ P, x ≠ v → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) :
    IsLeftStar G A C B v := by sorry

end SPGT.S13
