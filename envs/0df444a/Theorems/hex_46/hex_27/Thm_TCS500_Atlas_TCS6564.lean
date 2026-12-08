-- Prove2me | Theorems.hex_46.hex_27.Thm_TCS500_Atlas_TCS6564
-- name    : TCS500.Atlas.TCS6564
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:58.592239+00:00
-- url     : https://prove2.me/theorems/4627f0b9-1369-5262-a20f-1d66b8bfdbc9
-- title:
--   First-order definability of regular tree languages (TCS-6564)
-- statement:
--   Is there a deterministic algorithm that, given a finite bottom-up automaton A for finite unranked ordered labeled trees, always halts and decides whether some first-order sentence $\varphi$ using label predicates, strict descendant and sibling order satisfies A accepts t if and only if $t\models \varphi$ for every finite input tree t?
--
--   A tree is a finite nonempty set T of finite words over positive integers, containing the empty word $\varepsilon$, closed under prefixes, and such that $ui\in T$ implies $uj\in T$ for $1\le j\le i$. Its root is $\varepsilon$; the children of u are $u1,\ldots ,uk$ in that order. Each node has exactly one label from a nonempty finite alphabet $\Sigma$. There is no fixed bound on k. $Desc(x,y)$ means x is a proper prefix of y, so y is a strict descendant of x. $Sib(x,y)$ means $x=ui$ and $y=uj$ for the same parent u with $i<j$; it orders siblings, not all incomparable nodes. Equality and the unary predicates $P_{a}(x)$, one per label $a\in \Sigma$, complete the logical vocabulary. First-order sentences are finite formulas formed from these atomic predicates by Boolean connectives and quantification over individual nodes only, with any finite number of variables and alternations. No quantification over sets, counting quantifier or extra transitive-closure operator is allowed. The parent relation is definable from Desc. The lexicographic order used in the primary paper is equivalent to Desc plus Sib: x precedes y if $Desc(x,y)$, or some sibling s of t precedes it with s equal to or an ancestor of x and t equal to or an ancestor of y. Conversely Sib is definable from parent and lexicographic order. To fix a finite input presentation, a bottom-up automaton consists of a finite nonempty state set Q, a binary operation ⊕ and identity 0 making $(Q,\oplus ,0) a$ monoid, a table $\delta _{a}:Q\to Q$ for each $a\in \Sigma$, and an accepting subset $F\subseteq Q$. A node labeled a with ordered child states $q_{1},\ldots ,q_{k}$ receives state $\delta _{a}(q_{1}\oplus \cdots \oplus q_{k})$; the empty sum is 0. The tree is accepted when its root state lies in F. These finite tables, alphabet and state indices are explicitly encoded in binary; this is an algebraic bottom-up presentation of regular unranked tree languages. The algorithm must work for every valid finite presentation, without a complexity bound beyond termination. The sentence $\varphi$ may depend on A, but must be a single sentence for all finite trees and all their sizes.
--
--   Prove decidability by an algorithm that terminates correctly on every valid automaton description, or prove that this decision problem is undecidable. Recognizing trees with a fixed supplied automaton, deciding whether one supplied sentence agrees with an automaton, or testing definability in a fixed quantifier fragment does not decide existence of an arbitrary first-order definition.
-- source:
--   TCS-6564, First-order definability of regular tree languages, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6564. Mikołaj Bojańczyk and Luc Segoufin Tree Languages Defined in First-Order Logic with One Quantifier Alternation, Logical Methods in Computer Science 6(4:1), 20 October 2010. Full introduction and §2: finite unranked ordered trees, ancestor/lexicographic signatures and finite forest algebras. The effective result is for Δ₂, not all first-order sentences. https://lmcs.episciences.org/699. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Trees.lean (AtlasA.TCS6564).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS6564 :
    AtlasA.TCS6564 := by sorry
