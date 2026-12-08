-- Prove2me | Theorems.hex_41.hex_5f.Thm_TCS500_Atlas_TCS6199
-- name    : TCS500.Atlas.TCS6199
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:11.176206+00:00
-- url     : https://prove2.me/theorems/415f8937-3a3a-59dd-b4d7-ca0025b48487
-- title:
--   Decidability of contractibility for finite two-dimensional complexes (TCS-6199)
-- statement:
--   Is there an algorithm that, on every finite nonempty simplicial complex $K$ of dimension at most two, halts and decides whether $K$ is simple-homotopy equivalent to a point? Equivalently, can contractibility of all such $K$ be decided?
--
--   A finite abstract simplicial complex is a finite collection of nonempty finite vertex sets, called simplices, closed under taking nonempty subsets. A simplex with $r+1$ vertices has dimension $r$. The input explicitly lists its simplices, or equivalently its maximal simplices and their vertex labels. The promise is that every simplex has at most three vertices. Edges and triangles need not form a manifold or embed in Euclidean three-space.
--
--   An elementary collapse removes a pair $(\sigma,\tau)$ of simplices, where $\sigma$ is a codimension-one face of $\tau$ and the only simplex properly containing $\sigma$ is $\tau$. An elementary expansion is the inverse: add such a pair so that the result is again a simplicial complex and that pair could be collapsed immediately.
--
--   Simple-homotopy equivalence to a point means that a finite sequence of expansions and collapses takes $K$ to a complex consisting of a single vertex. New vertices may be introduced; intermediate complexes may be larger and have dimension greater than two. There is no prescribed bound on the number of moves, number of vertices or intermediate dimension. Relabeling vertices has no mathematical effect.
--
--   For comparison with the topological formulation, the geometric realization $|K|$ is obtained by gluing an ordinary Euclidean simplex for each face along its common subfaces. It is contractible if its identity map can be continuously deformed to a constant map: there exist $p\in|K|$ and a continuous
--
--
--   $$
--   H:|K|\times[0,1]\longrightarrow |K|,\qquad H(x,0)=x,\quad H(x,1)=p.
--   $$
--
--
--   For a finite complex, being contractible is equivalent to having the simple-homotopy type of a point, as recalled in the sources.
--
--   The algorithm is a single deterministic Turing machine acting on the finite encoding. It must give the correct yes/no answer and terminate on both contractible and noncontractible inputs. No polynomial-time or other running-time bound is required. There is no promise that $K$ is already contractible or simply connected, and no contraction certificate is supplied.
--
--   This is specifically recognition of the simple-homotopy type of a point. The card does not ask to decide equivalence of an arbitrary pair of complexes. It also does not restrict allowed moves to collapses alone, or impose a fixed expansion budget.
--
--   Prove the existence of a total decision algorithm for this input class, or prove that no such algorithm exists. A procedure that eventually finds a contraction on yes-instances but may run forever on no-instances is insufficient. A hardness theorem ruling out efficient algorithms does not establish undecidability.
-- source:
--   TCS-6199, Decidability of contractibility for finite two-dimensional complexes, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6199. Bauer, Ulrich; Rathod, Abhishek; Spreer, Jonathan Parametrized Complexity of Expansion Height, Introduction, page 13:2; Definitions 1–2, pages 13:3–13:4; Theorem 3 and the following decidability paragraph, page 13:4. https://doi.org/10.4230/LIPIcs.ESA.2019.13. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Complexes.lean (Atlas500.B.tcs6199).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS6199 :
    Atlas500.B.tcs6199 := by sorry
