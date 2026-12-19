-- Prove2me | Theorems.hex_29.hex_8a.Thm_LinearSAT_dpll_sound
-- name    : LinearSAT.dpll_sound
-- status  : Proved
-- author  : @kaoru123XD
-- created : 2026-12-19T01:14:57.047588+00:00
-- url     : https://prove2.me/theorems/298a10dc-d900-54b7-b681-18893c68d698
-- title:
--   Soundness of DPLL refutations under assumptions
-- statement:
--   Let $G$ be any finite set of literals and $D$ any finite set of clauses. Write $G\vdash D$ for derivability by Conflict, Unit, Elimination, Reduction and Split. Then
--
--   $$
--   G\vdash D \ \Longrightarrow\
--   \neg\exists v,\ (\forall (i,b)\in G,\ v(i)=b)\land v\models D .
--   $$
--
--   No consistency hypothesis is imposed on $G$. At $G=\varnothing$, any finite refutation certifies unsatisfiability. This is the correctness obligation for a solver returning a refutation.
-- source:
--   U. Berger, A. Lawrence, F. Nordvall Forsberg and M. Seisenberger, Extracting Verified Decision Procedures: DPLL and Resolution, LMCS 11(1:6), 2015, pp. 4–5, Definition 2.2 and Remark 3.1. https://lmcs.episciences.org/766/pdf#page=4 Theorem 3.2 (Soundness), p. 5.

import Definitions.hex_48.hex_69.Def_LinearSAT_DPLL

open LinearSAT

theorem LinearSAT.dpll_sound (G : Clause) (D : CNF) (h : Refutes G D) :
    ¬ Compatible G D := by sorry
