-- Prove2me | Theorems.hex_24.hex_99.Thm_TCS500_Atlas_TCS6508
-- name    : TCS500.Atlas.TCS6508
-- status  : Proved
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:19.406573+00:00
-- url     : https://prove2.me/theorems/249953bd-0971-5fc8-a3be-0f60d648ac07
-- title:
--   Deque conjecture (TCS-6508)
-- statement:
--   Is there an absolute constant $C\ge1$ such that, for every finite binary search tree $T_0$ with $n\ge0$ distinct ordered keys and every legal sequence $\mathcal S$ of $m\ge0$ deque operations, the specified bottom-up splay implementation satisfies
--
--
--   $$
--
--   W(T_0,\mathcal S)\le C(n+m)?
--
--   $$
--
--
--   The operations are insertion of a new minimum or maximum and deletion of the current minimum or maximum. Insertions make the new key the root; deletions splay the requested extremum to the root and remove it. The cost $W$ counts operation overhead, search edges and rotations as defined below.
--
--   A binary search tree is a finite rooted tree with at most one left child and one right child per node. Each node carries a key; all keys in its left subtree are smaller, and all keys in its right subtree are larger. Keys are opaque elements of a totally ordered set and are used only through order comparisons. The initial tree may have any shape and is supplied as a tree, rather than built by charged insertions. The $n$ term in the target is its allowed initial credit.
--
--   Insert-min supplies a key smaller than every currently present key. Allocate a new node with that key, no left child, and the former root as its right child; it becomes the root. Insert-max is symmetric. Both operations are allowed on an empty tree. Legality is promised, so no search to verify the new key’s extremal status is performed. A key that was deleted may be inserted again whenever the current extremal-order condition permits it.
--
--   Delete-min is allowed only on a nonempty tree. Follow left-child pointers from the root until reaching the leftmost node $x$, splay $x$ to the root, remove it and make its right child the root of the remaining tree. Delete-max follows right-child pointers, splays the rightmost node and retains its left subtree. Removing the only node leaves the tree empty. There are no searches for internal keys, other update operations, balance conditions or promises about the order of deletions.
--
--   A right rotation at a node $p$ with left child $x$ makes $x$ replace $p$, makes $p$ the right child of $x$, and makes the former right subtree of $x$ the left subtree of $p$, preserving all other attachments. A left rotation is the mirror image. Parent pointers and the root pointer are updated as needed. To splay $x$, repeat until it is the root: if its parent $p$ is the root, rotate $x$ above $p$ (zig); if $x,p$ are both left children or both right children of their respective parents, first rotate $p$ above its parent and then $x$ above $p$ (zig-zig); otherwise rotate $x$ above $p$ and then above its new parent (zig-zag). These are the standard bottom-up rules; the algorithm is fixed, not a choice among tree heuristics.
--
--   Let $e$ be the total number of child edges traversed while finding extrema for deletions, and $r$ the total number of single rotations performed by all splay steps. Define $W=m+e+r$. A node has a constant number of child and parent pointers. Reading or changing one such pointer, comparing keys, allocating or deleting one node and executing a branch are constant-cost primitives. The standard direct implementation takes time within constant factors of $W$, since each search edge, rotation and operation uses only a constant amount of additional work. Key bit lengths, memory-allocation system overhead and an alternative implementation’s avoidable extra work are not part of this combinatorial cost model.
--
--   The conjecture is a bound on the entire sequence, including sequences with insertions and deletions interleaved arbitrarily. It does not assert a constant worst-case cost for an individual deletion. The constant $C$ must be independent of $n,m$, all keys, the initial shape and the operation sequence. The empty sequence has cost zero.
--
--   Give a complete mathematically correct Lean-checked proof of the displayed universal bound or its logical negation. A negative proof must show that for every proposed constant $C$ there is a legal finite initial tree and sequence with $W>C(n+m)$; equivalently, the cost ratio is unbounded over nonempty instances.
--
--   A constant-cost deque implemented by a different data structure does not answer this question. A slowly growing nonconstant amortized factor, a guarantee for only deletion sequences or special initial shapes, and a nonconstant competitive ratio against an optimal search tree do not establish the full linear bound. No additive approximation tolerance is allowed.
-- source:
--   TCS-6508, Deque conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6508. Seth Pettie Splay Trees, Davenport-Schinzel Sequences, and the Deque Conjecture, 14 July 2007; Introduction p.2, operation convention; Theorem 5.1 p.9; published at SODA 2008 https://arxiv.org/abs/0707.2160v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Splay.lean (TCS500.Full.D.dequeConjecture).

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

theorem TCS500.Atlas.TCS6508 :
    TCS500.Full.D.dequeConjecture := by sorry
