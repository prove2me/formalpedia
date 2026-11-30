-- Prove2me | Theorems.hex_05.hex_2d.Thm_StudentTeacher976_Adaptivity_source_least_witness_search
-- name    : StudentTeacher976.Adaptivity.source_least_witness_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T00:05:49.608455+00:00
-- url     : https://prove2.me/theorems/052dae80-0b3e-509c-9a11-bb96c9c22677
-- title:
--   Uniform implementation of the source’s exact optional least witness
-- statement:
--   Let $i\ge0$, let $L$ be a language of binary words, and let $W$ be a bounded existential presentation of $L$ at level $i$. Write $b_W$ for its exact witness-width polynomial and $\operatorname{least}_W(x)$ for the first valid word in the published lexicographic enumeration of all words of length $b_W(|x|)$, with no value when there is no witness.
--
--   There are uniform functions $D,G\in\mathrm{FP}^{\Sigma_{i+1}^p}$ such that, for every input $x$,
--
--   $$
--   \begin{aligned}
--   |G(x)|&=b_W(|x|),\\
--   D(x)=1&\quad\Longleftrightarrow\quad x\in L,\\
--   \operatorname{least}_W(x)&=
--   \begin{cases}
--   \operatorname{some}(G(x)),&D(x)=1,\\
--   \operatorname{none},&D(x)=0.
--   \end{cases}
--   \end{aligned}
--   $$
--
--   The first output bit of $D$ is the displayed membership indicator. The equality identifies the actual enumerated source choice, rather than merely an arbitrary valid witness. It is valid on empty inputs, negative instances and zero witness widths.
--
--   This is a canonical-choice implementation for the fixed-teacher development. It preserves the additional Sigma oracle level used by bounded witness search.
--
--   **Formalization Note.** The equality uses the existing optional-value definition `leastWitness`. In particular, a successful empty witness and absence of a witness remain distinct results.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), Section3.1 pp.19–20, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, fixed-language/witness and fixed-teacher setup. Derived canonical tie-breaking implementation for the mission’s published wordsOfLength/leastWitness definitions (Definitions.Def_StudentTeacher976_Adaptivity_Teacher), not a separately numbered assertion in the paper. Algorithmic source: Barak, Introduction to Theoretical Computer Science, Section16.1, Theorem16.1 and Algorithm16.2, printedpp.503–505/PDFpp.3–5, https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.source_least_witness_search (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ D G : Word → Word,InFP (i+1) D ∧ InFP (i+1) G ∧
      ∀ x,(G x).length=W.length.eval x.length ∧
        ((D x).headD false=true ↔ x∈L) ∧
        leastWitness W x=(if (D x).headD false=true then some (G x) else none) := by sorry
