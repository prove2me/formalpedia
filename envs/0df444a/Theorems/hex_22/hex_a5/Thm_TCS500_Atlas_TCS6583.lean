-- Prove2me | Theorems.hex_22.hex_a5.Thm_TCS500_Atlas_TCS6583
-- name    : TCS500.Atlas.TCS6583
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:32.220688+00:00
-- url     : https://prove2.me/theorems/22a59172-927e-523e-b6a1-10f0114cb6e2
-- title:
--   Barendregt–Geuvers–Klop conjecture (TCS-6583)
-- statement:
--   For every pure type system $(S,A,R)$ defined below, does weak normalization of every typable term imply strong normalization of every typable term?
--
--   A pure type system has sorts $S$, axioms $A\subseteq S^2$ and product rules $R\subseteq S^3$. The finite terms are variables, sorts, applications $tu$, abstractions $\lambda x:B.t$, and products $\Pi x:B.C$, up to renaming bound variables. Variables come from a countably infinite set. A context is a finite sequence of declarations of distinct variables. The typing judgment is the least relation satisfying the following rules, with $s,s_1,s_2,s_3$ ranging over sorts and each fresh declaration using a new variable.
--
--   For $(s_1,s_2)\in A$, derive $\varnothing\vdash s_1:s_2$. From $\Gamma\vdash B:s$, derive $\Gamma,x:B\vdash x:B$ for fresh $x$. Weaken $\Gamma\vdash t:B$ to $\Gamma,x:C\vdash t:B$ if $\Gamma\vdash C:s$ and $x$ is fresh.
--
--   From $\Gamma\vdash B:s_1$, $\Gamma,x:B\vdash C:s_2$ and $(s_1,s_2,s_3)\in R$, derive $\Gamma\vdash(\Pi x:B.C):s_3$. From $\Gamma,x:B\vdash t:C$ and $\Gamma\vdash(\Pi x:B.C):s$, derive $\Gamma\vdash(\lambda x:B.t):(\Pi x:B.C)$. From $\Gamma\vdash t:(\Pi x:B.C)$ and $\Gamma\vdash u:B$, derive $\Gamma\vdash tu:C[u/x]$. Finally, from $\Gamma\vdash t:B$, $\Gamma\vdash C:s$ and $B=_\beta C$, derive $\Gamma\vdash t:C$.
--
--   One beta step contracts $(\lambda x:B.t)u$ to $t[u/x]$ at any subterm, including inside annotations and product types. Substitution avoids capture, and $=_\beta$ is the reflexive, symmetric, transitive closure of these steps. A term is typable if it has a type in some finite context. Weak normalization means each typable term has a finite reduction to a term with no beta redex. Strong normalization means every reduction from every typable term is finite. Both notions include open terms. The system may be infinite, undecidable or nonfunctional.
--
--   Prove that every pure type system in which all typable terms are weakly beta-normalizing is strongly beta-normalizing, or exhibit a pure type system that is weakly normalizing for every typable term but has a typable term admitting an infinite beta-reduction sequence.
-- source:
--   TCS-6583, Barendregt–Geuvers–Klop conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6583. Morten Heine Sørensen Weak versus strong normalization for pure type systems — TLCA Problem 9, Problem dated 1993; list updated 4 February 2014; statement, attribution and restricted 1997/2001 results. https://tlca.di.unito.it/opltlca/problem9.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Languages.lean (AtlasA.TCS6583).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS6583 :
    AtlasA.TCS6583 := by sorry
