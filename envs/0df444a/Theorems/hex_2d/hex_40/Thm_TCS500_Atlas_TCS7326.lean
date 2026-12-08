-- Prove2me | Theorems.hex_2d.hex_40.Thm_TCS500_Atlas_TCS7326
-- name    : TCS500.Atlas.TCS7326
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:29.324696+00:00
-- url     : https://prove2.me/theorems/2d403245-8645-502c-9932-f44a88f1cd63
-- title:
--   Worst-case logarithmic dynamic planar convex hulls (TCS-7326)
-- statement:
--   Does there exist one uniform deterministic data structure and an absolute constant $K\ge1$ that maintain a finite set $P\subset\mathbb R^2$, initially empty, with the following guarantees on every finite valid online sequence? Each point insertion, point deletion and extreme-point query takes at most $K\log_2(n+2)$ worst-case real-RAM steps, where $n$ is the larger set size immediately before and after that operation. The stored representation uses at most $K(1+|P|)$ cells. Given any $u\in\mathbb R^2\setminus\{0\}$, an extreme-point query returns a point $p\in P$ maximizing $\langle u,p\rangle$, or an empty marker if $P=\varnothing$.
--
--   Insert receives the two exact real coordinates of a point not currently in $P$, adds it and returns a stable handle. Delete receives a valid handle for a currently present point and removes that point; the handle then becomes invalid. A previously deleted coordinate pair may be inserted again with a new handle. A handle is only a reference to an item, not an encoding of free auxiliary information. Each live handle must remain usable until its item is deleted, including across internal restructuring.
--
--   For $u=(u_x,u_y)$ and $p=(p_x,p_y)$, the objective is $\langle u,p\rangle=u_xp_x+u_yp_y$. Any maximizing point is acceptable, chosen deterministically by the algorithm. All finite sets are allowed: no general-position, distinct-x-coordinate, noncollinearity, convex-position or bounded-coordinate promise is made. Updates may occur in arbitrary order. A query returns only one point or an empty marker, not a cyclic list of the entire convex hull, its edges, or all changes caused by an update.
--
--   Use an algebraic real RAM with a fixed finite program. A cell stores an exact real scalar, a pointer or a constant-size control value. Copying a cell, reading or writing an addressed cell, following or changing a pointer, comparison, branching, exact real addition, subtraction, multiplication and division by a nonzero value each cost one step. Allocating or releasing a constant-size record also costs one step. The program contains only fixed rational numerical constants and uses ordinary discrete address bookkeeping; a real coordinate is not an address encoding. No floor, bit extraction from a real, arbitrary-precision packing primitive, unbounded parallel operation, randomness, advice or oracle is supplied. There is no charge for coordinate bit length: these are exact real-arithmetic costs, not rational-input bit complexity.
--
--   All stored points, handles, indexes, auxiliary records and retained historical information count toward space. All comparisons, rebuilding, initialization and query work count toward time. Initialization on the empty set takes constant time and space. Between operations at most $K(1+|P|)$ cells are retained; during an operation at most $K(1+n)$ cells, including its workspace, are used, after enlarging the same universal constant if necessary. The client holds input coordinates and handles but supplies no uncharged index or preprocessing. Deleted data may be retained only within the current space bound.
--
--   The algorithm must finish each operation and return its answer before seeing the next. It has no advance knowledge of the sequence length, future operations, maximum eventual set size or coordinate values. The one program and constant $K$ work for every sequence and every direction. Both time and space are measured against current size; an occasional expensive update cannot be paid for by averaging over other operations. Reading two input coordinates or returning one stored point takes constant work.
--
--   Give a complete mathematically correct Lean-checked proof of the displayed existence proposition or its logical negation. A positive proof must establish exact answers, linear total storage and a logarithmic bound for every individual insertion, deletion and query, with all rebuilding and workspace charged. A negative proof must rule out all data structures in the stated model unconditionally; a conditional lower bound is only a conditional result.
--
--   Logarithmic amortized updates, expected bounds, ordered or one-sided update restrictions, and data structures requiring superlinear storage do not meet the full target. An argument that explicitly reporting a changed hull can have linear output size does not refute this one-point query interface.
-- source:
--   TCS-7326, Worst-case logarithmic dynamic planar convex hulls, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7326. Riko Jacob; Gerth Stølting Brodal Dynamic Planar Convex Hull, 28 February 2019 full version of FOCS 2002 results; Theorems 1–2 p.2, §§2.1–2.2 pp.5–6 and §12 p.81 https://arxiv.org/abs/1902.11169v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/RealExtra.lean (TCS500.Full.D.RealExtra.dynamicHull).

import Definitions.hex_93.hex_6b.Def_TCS500_D_Analysis

theorem TCS500.Atlas.TCS7326 :
    TCS500.Full.D.RealExtra.dynamicHull := by sorry
