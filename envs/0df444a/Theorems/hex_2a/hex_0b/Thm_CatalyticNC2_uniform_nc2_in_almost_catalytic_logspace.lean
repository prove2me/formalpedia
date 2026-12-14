-- Prove2me | Theorems.hex_2a.hex_0b.Thm_CatalyticNC2_uniform_nc2_in_almost_catalytic_logspace
-- name    : CatalyticNC2.uniform_nc2_in_almost_catalytic_logspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:11:40.26094+00:00
-- url     : https://prove2.me/theorems/2a0b8129-1ce5-5e0c-a69e-30b364c247a2
-- title:
--   Theorem 2(2), uniform form: logspace-uniform $\mathsf{NC}^2$ is in almost catalytic logspace
-- statement:
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   Let $A$ be a language and $a$ a natural number, and suppose $A$ has uniform depth $d(n)=a\,\ell(n)^2$, that is, a logspace transducer maps every input $w$ to a valid circuit-evaluation instance of depth bound at most $a\,\ell(|w|)^2$ whose value is true exactly when $w\in A$.
--
--   Then there are one deterministic catalytic machine $M$ and one constant $c$ such that for **every** input $w$ and every initial catalytic tape $\tau$ of length $(|w|+2)^c$, the machine $M$ on input $w$ halts within
--
--   $$(|w|+2)^{\,c\,\lfloor\log_2\ell(|w|)\rfloor}$$
--
--   steps, outputs the single bit that is true exactly when $w\in A$, keeps its work head on the first $c\,\ell(|w|)\,\lfloor\log_2\ell(|w|)\rfloor$ cells of the work tape, and halts with the catalytic tape equal to $\tau$.
--
--   So every language decided by logspace-uniform fan-in-2 circuits of depth $O(\log^2 n)$, in particular every language in logspace-uniform $\mathsf{NC}^2$, is decided in time $n^{O(\log\log n)}$ with $O(\log n\log\log n)$ clean space and polynomial catalytic space. This is the claim in the title of the source.
--
--   **Formalization Note** The machine is total: it halts and restores the tape on every input. The hypothesis is the reduction form of uniformity described in the definition; the conversion from a textbook uniform family to that form, and the classes $\mathsf{NC}^2$ and "almost catalytic logspace" themselves, are not formalized.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 2, Theorem 2 ("For explicit (or logspace-uniform) polynomial-size, fan-in-2 Boolean circuits") and the paragraph "Minor edge cases and variants" ("The same bounds hold for logspace-uniform families of polynomial-size circuits, provided gate descriptions are logspace-accessible in polynomial time and a depth bound D is supplied")

import Mathlib
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform

namespace CatalyticNC2

theorem uniform_nc2_in_almost_catalytic_logspace (A : List Bool → Prop) (a : ℕ)
    (hA : UniformDepth A fun n => a * (CatalyticMatching.General.logBudget n) ^ 2) :
    ∃ (M : CatalyticMatching.General.Machine) (c : ℕ),
      ∀ (w τ : List Bool), τ.length = (w.length + 2) ^ c →
        ∃ v : Bool, (v = true ↔ A w) ∧
          Evaluates M w τ [v]
            (c * CatalyticMatching.General.logBudget w.length *
              Nat.log 2 (CatalyticMatching.General.logBudget w.length))
            ((w.length + 2) ^
              (c * Nat.log 2 (CatalyticMatching.General.logBudget w.length))) := by sorry

end CatalyticNC2
