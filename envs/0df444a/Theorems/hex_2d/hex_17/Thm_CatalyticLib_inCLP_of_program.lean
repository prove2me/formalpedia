-- Prove2me | Theorems.hex_2d.hex_17.Thm_CatalyticLib_inCLP_of_program
-- name    : CatalyticLib.inCLP_of_program
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:43:22.593631+00:00
-- url     : https://prove2.me/theorems/2d175c97-3665-5965-ab95-30c1e71701db
-- title:
--   A register program of logarithmic width and polynomial time puts a problem in polynomial-time catalytic logspace
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$. The register language is the one of the platform's catalytic matching development: a program has $R$ registers holding numbers below $2^W$ for a width $W$, a two-way input head, a head on the catalytic tape and an append-only output; a *state* records the registers, the two head positions, the catalytic tape and the output.
--
--   Let $D$ be a set of inputs, $\mathrm{Rel}$ a relation between inputs and outputs, $R\ge1$ a number of registers, $c\ge1$ and $q$ constants, $P$ a program with $R$ registers and $p$ a polynomial with natural coefficients. Suppose that for every input $x\in D$ and every catalytic tape $\tau$ of length $p(|x|)$, the program $P$, run at width $c\,\ell(|x|)$ from its initial state with tape $\tau$, halts within $(|x|+2)^q$ steps with the tape equal to $\tau$ and an output $o$ with $\mathrm{Rel}(x,o)$. Then the problem $(D,\mathrm{Rel})$ is in polynomial-time catalytic logspace, in the sense of the platform's catalytic matching development.
-- source:
--   Standard simulation lemmas used to prove closure under logspace reductions (composition by recomputation); no single source. Stated for the machine model of H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

/-- As `inCL_of_program`, with a polynomial bound on the number of program steps. -/
theorem inCLP_of_program (D : List Bool → Prop) (Rel : List Bool → List Bool → Prop)
    (R c q : ℕ) (hR : 1 ≤ R) (hc : 1 ≤ c) (P : CatalyticMatching.Impl.Prog R)
    (p : Polynomial ℕ)
    (h : ∀ x : List Bool, D x → ∀ τ : List Bool, τ.length = p.eval x.length →
      ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
        CatalyticMatching.Impl.Exec x (c * CatalyticMatching.General.logBudget x.length) P
          (CatalyticMatching.Impl.initSt x τ) s' t ∧
        s'.cat = τ ∧ Rel x s'.out ∧ t ≤ (x.length + 2) ^ q) :
    CatalyticMatching.General.InCLP D Rel
 := by sorry

end CatalyticLib
