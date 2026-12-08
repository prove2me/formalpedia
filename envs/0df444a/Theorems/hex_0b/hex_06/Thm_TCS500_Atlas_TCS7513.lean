-- Prove2me | Theorems.hex_0b.hex_06.Thm_TCS500_Atlas_TCS7513
-- name    : TCS500.Atlas.TCS7513
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:21.760487+00:00
-- url     : https://prove2.me/theorems/0b060330-3e13-570e-a387-baeba2f731d8
-- title:
--   Dichotomy for deletion resilience of relational queries (TCS-7513)
-- statement:
--   For every fixed finite relational schema and every fixed Boolean union of conjunctive queries $q$, is $\operatorname{RES}(q)$ either in deterministic polynomial time or NP-complete under polynomial-time many-one reductions?
--
--   An input consists of a finite bag database $D$ and a nonnegative integer $k$. It belongs to $\operatorname{RES}(q)$ if at most $k$ individual tuple occurrences can be deleted so that $q$ becomes false. All occurrences may be deleted, and all relation arities and self-joins are allowed.
--
--   A schema is a finite list of relation names of positive integer arity. A bag database gives an explicit list of tuple occurrences for each relation; duplicates are allowed and count as separate deletions. Domain values are finite binary strings. Multiplicities are represented by repeated occurrences, not exponentially compressed binary counts. The budget k is written in binary. Input length is the bit length of these lists and the budget.
--
--   The fixed query is a finite disjunction of Boolean conjunctive queries. Each disjunct is an existentially quantified, nonempty finite conjunction of relational atoms using variables, with no constants, equality, inequality, negation or function symbols. Every variable occurs in an atom. A disjunct is true when a variable assignment maps every atom to a tuple whose remaining multiplicity is positive. Repeated uses of one relation and disconnected conjunctions are permitted. Query truth uses the support of the remaining database, while deletion cost counts occurrences. The empty database therefore makes the query false. The minimum deletion cost is called its resilience; it is zero if the query is already false.
--
--   Only D and k vary in RES(q); the schema and query are fixed, so running-time constants and polynomial degree may depend on them. Use the shared definitions of [P and NP](https://vaclavrozhon.github.io/atlas/definitions.html#p-np). NP-completeness means membership in NP and polynomial-time many-one hardness for every NP language. The proposition asks whether an intermediate complexity can occur anywhere in this family. It does not demand an effective syntactic classifier or the stronger algebraic characterization from the source, and it does not assume P differs from NP.
--
--   Give a complete Lean-checked proof or refutation of the stated proposition. Results for a restricted query family do not settle its universal scope. A conditional negative result must retain its unproved assumptions and is not an unconditional refutation.
-- source:
--   TCS-7513, Dichotomy for deletion resilience of relational queries, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7513. Manuel Bodirsky; Žaneta Semanišinová; Carsten Lutz The Complexity of Resilience Problems via Valued Constraint Satisfaction Problems, LICS 2024, DOI 10.1145/3661814.3662071; Introduction, Section 8 and Conjecture 8.17. The decision dichotomy is a stated consequence of the stronger conjecture. https://www.informatik.uni-leipzig.de/kr/research/papers/2024/BSL24.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Databases.lean (TCS500.Full.D.resilience).

import Definitions.hex_37.hex_3c.Def_TCS500_D_Logic

theorem TCS500.Atlas.TCS7513 :
    TCS500.Full.D.resilience := by sorry
