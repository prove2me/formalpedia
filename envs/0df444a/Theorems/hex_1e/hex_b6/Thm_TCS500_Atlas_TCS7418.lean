-- Prove2me | Theorems.hex_1e.hex_b6.Thm_TCS500_Atlas_TCS7418
-- name    : TCS500.Atlas.TCS7418
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:17.292501+00:00
-- url     : https://prove2.me/theorems/1eb6fa39-bc76-56aa-851e-84d6af45e0be
-- title:
--   Deciding MSO-definable choice on the infinite binary tree (TCS-7418)
-- statement:
--   Given a monadic second-order formula $\varphi(X,Y)$ over the full infinite binary tree, is it decidable whether there is an MSO formula $\theta(X,Y)$ defining a partial function with exactly the same domain as $\varphi$ and with graph contained in $\varphi$?
--
--   The tree domain is $\{0,1\}^*$, including the empty word. Its signature contains the two labelled child relations $\operatorname{child}_0(u,u0)$ and $\operatorname{child}_1(u,u1)$, and equality. First-order variables range over nodes and monadic second-order variables over all subsets of nodes, finite or infinite. Formulas use Boolean connectives and quantification of either kind. The input has exactly the indicated two free set variables and no other free variables or external set parameters.
--
--   For each subset X, write $R_X=\{Y:\mathcal T\models\varphi(X,Y)\}$. A candidate $\theta$ must satisfy: for all X,Y, $\theta(X,Y)$ implies $\varphi(X,Y)$; and for every X with $R_X$ nonempty, there is exactly one subset Y satisfying $\theta(X,Y)$. When $R_X$ is empty, $\theta$ has no witness. The same finite formula $\theta$ must work for all X. There is no causality, finite-state transducer, cardinality bound on $R_X$, or definability restriction on X. The decision algorithm is an ordinary Turing machine on formula syntax and must halt on every formula. It need only decide existence; producing $\theta$ is an optional stronger result.
--
--   Give a complete Lean-checked terminating decision algorithm and proof of equivalence to existence of the specified formula $\theta$, or prove this existence problem undecidable. Showing that some relations lack uniformizers does not prove that recognizing the uniformizable relations is undecidable.
-- source:
--   TCS-7418, Deciding MSO-definable choice on the infinite binary tree, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7418. Alexander Rabinovich On Uniformization in the Full Binary Tree, Introduction, definition of uniformizer and principal cross-section theorems. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2022.77. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Trees.lean (AtlasA.TCS7418).

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

theorem TCS500.Atlas.TCS7418 :
    AtlasA.TCS7418 := by sorry
