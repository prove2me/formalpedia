-- Prove2me | Theorems.hex_43.hex_42.Thm_MIPRE_Cost_Prog_searchProg_runs
-- name    : MIPRE.Cost.Prog.searchProg_runs
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-12T16:26:39.731808+00:00
-- url     : https://prove2.me/theorems/4342da49-7184-452f-a3ea-b1eff467ab3d
-- title:
--   The hardcoded search program halts once the start-level string is produced and the semidecider accepts it
-- statement:
--   We work in the ambient cost model (programs `Prog` on binary-tree data, timed semantics, `Prog.Runs p x r t`: the program $p$ on the input $x$ halts with $r$ at cost $t$). A universal machine $U$ (`UniversalMachine`) is a closed program $U.\mathrm{univ}$ with a polynomial overhead such that every run of a program $c$ on $v$ with result $r$ yields a run of $U.\mathrm{univ}$ on the pair $(\mathrm{encode}(c), v)$ with the same result, and conversely $U.\mathrm{univ}$ halts on $(\mathrm{encode}(c), v)$ only if $c$ halts on $v$, with the same result.
--
--   The compressibility criterion (Lin's criterion, blueprint `lem:compressible-criterion-nested`) adds a *search branch* to the self-referential decider of the recursive compression argument: at each level the decider tests, under a budget, whether a semidecision procedure $S$ accepts the string at the start level $m$ of the recursion. The program tested is the search program with its data hardcoded. For a universal program $\mathrm{univ}$ and a program $S$, $\mathrm{searchProg}(\mathrm{univ}, S)$ expects the pair of $d = \mathrm{encode}(((c', (e, (m, m))), m))$ and an (ignored) input: it runs $\mathrm{univ}$ on the first component of $d$, i.e. simulates $c'$ on the encoded triple $(e, (m, m))$ to obtain a value $x$ (the string at the start level), and then runs $S$ on the pair $\texttt{cons}(x, \mathrm{encode}(m))$. The s-m-n map $\mathrm{hardcode}(p, d) = \texttt{let\_}\,(\texttt{cons}\,(\texttt{const}\,d)\,(\texttt{var}\,0))\ p$ fixes $d$, so that $\mathrm{hardcode}(\mathrm{searchProg}(\mathrm{univ}, S), d)$ is a program to be run on the empty input `nil`.
--
--   Let $U$ be a universal machine, $S$ a closed program (well-scoped in one variable), $c', e$ programs, $m \in \mathbb{N}$, and $x, r$ data. Suppose that $c'$ on $\mathrm{encode}((e, (m, m)))$ halts with $x$ (at some cost $t_x$) and that $S$ on $\texttt{cons}(x, \mathrm{encode}(m))$ halts with $r$ (at some cost $t_s$). Then
--
--   $$ \exists T,\qquad \mathrm{hardcode}\bigl(\mathrm{searchProg}(U.\mathrm{univ}, S),\ \mathrm{encode}(((c', (e, (m,m))), m))\bigr)\ \text{on the input `nil` halts with } r \text{ at cost } T. $$
--
--   This is the forward direction of the correctness of the search branch; with its converse `searchProg_halts_of` it shows that the search branch of the decider fires exactly when $S$ halts on the string at the start level, which is what the proof of `compressibility_criterion_nested` uses (the search eventually fires if the start string lies outside the class recognized by $S$).
--
--   **Formalization Note**. The statement is `MIPRE.Cost.Prog.searchProg_runs`; the triple $(e, (m, m))$ carries the start level $m$ twice because the decider's input is $(c', (e, (m, n)))$ with $m$ the start level and $n$ the current level, and the search is about the string at $n = m$. The semidecider $S$ receives the pair $\texttt{cons}(x, \mathrm{encode}(m))$, in the per-level form of the criterion where $S$ halts on $(x, n)$ iff $x \notin B_1(n)$. No cost bound is claimed (only the existence of a halting run), since the decider tests halting within a budget that is then taken large enough.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Compression.lean#L348-L370; internal lemma of the formalization of blueprint lem:compressible-criterion-nested (the search branch of Lin's compressibility criterion, lem:compressible-criterion)

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Computability.Halting
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_26.hex_5a.Def_MIPRE_Foundations_Cost_BitQuery
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_bb.hex_f0.Def_MIPRE_Foundations_Cost_Succinct
import Definitions.hex_3a.hex_08.Def_MIPRE_Foundations_Cost_Clocked
import Definitions.hex_f8.hex_90.Def_MIPRE_Foundations_Cost_Threshold
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_c5.hex_03.Def_MIPRE_Foundations_Compression

open MIPRE
open MIPRE.Cost
open MIPRE.Cost.Prog
open Polynomial

theorem MIPRE.Cost.Prog.searchProg_runs (U : UniversalMachine) {S : Prog} (hS : S.WellScoped 1)
    {c' e : Prog} {m : ℕ} {x r : Data} {tx ts : ℕ}
    (hx : c'.Runs (encode (e, (m, m))) x tx) (hSr : S.Runs (.cons x (encode m)) r ts) :
    ∃ T, (hardcode (searchProg U.univ S) (encode ((c', (e, (m, m))), m))).Runs .nil r T := by sorry
