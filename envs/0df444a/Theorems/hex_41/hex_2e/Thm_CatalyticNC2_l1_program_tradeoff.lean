-- Prove2me | Theorems.hex_41.hex_2e.Thm_CatalyticNC2_l1_program_tradeoff
-- name    : CatalyticNC2.l1_program_tradeoff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:08:27.06969+00:00
-- url     : https://prove2.me/theorems/412eb7dd-6a3e-57e3-ba01-15f343facd43
-- title:
--   A register program for the depth versus space tradeoff
-- statement:
--   This is the register-program form of the main tradeoff theorem: the algorithm itself, before it is compiled to a Turing machine.
--
--   The register language is the one used by the platform's catalytic matching development: a program has a fixed number of registers holding numbers below $2^w$ for a width $w$, a read-only input head, a head on the catalytic tape and an output, and is built from register arithmetic, head moves, catalytic writes, emits, conditionals and loops. Initially all registers are $0$ except register $0$, which holds the input length plus $2$. Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   There are a number of registers $R\ge1$, a width constant $c\ge1$, an exponent $k$ and one program $P$ with the following property. Let $I$ be a valid circuit-evaluation instance with depth bound $D$, let $1\le b\le D$, and put $x=1^b0\cdot\operatorname{enc}(I)$, $n=|x|$, $L=\lceil D/b\rceil$ and
--
--   $$\omega=\ell(n)+b+L\,\lfloor\log_2(b+2)\rfloor .$$
--
--   Then for every catalytic tape $\tau$ with $|\tau|\ge(L+1)\,n^{k}\,2^{kb}$, the program $P$ run on $(x,\tau)$ with registers of width $c\,\omega$ terminates within
--
--   $$n^{k}\,2^{k\,(b+L\lfloor\log_2(b+2)\rfloor)}$$
--
--   program steps, leaves the catalytic tape equal to $\tau$, and has output exactly the value of the designated output gate.
--
--   Together with the wide-register compiler and the width program, this implies Theorem 1. It isolates what remains: writing the algorithm of Sections 2 to 5 as a program and proving it correct.
--
--   **Formalization Note** A fixed number of registers of width $c\,\omega$ gives $O(\log n+b+L\log(b+2))$ clean bits in total. The catalytic tape may be longer than the stated bound; the extra cells must be left as they are.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1, Theorem 1, and its proof on p. 8 to 9 (reduction step: the algorithm as a register program)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

theorem l1_program_tradeoff :
    ∃ (R c k : ℕ) (P : CatalyticMatching.Impl.Prog R), 1 ≤ R ∧ 1 ≤ c ∧
      ∀ (b : ℕ) (I : Instance), I.Valid → 1 ≤ b → b ≤ I.depthBound →
        let x : List Bool := unary b ++ I.encode
        let n : ℕ := x.length
        let L : ℕ := (I.depthBound + (b - 1)) / b
        ∀ τ : List Bool, (L + 1) * n ^ k * 2 ^ (k * b) ≤ τ.length →
          ∃ (s' : CatalyticMatching.Impl.St R) (t : ℕ),
            CatalyticMatching.Impl.Exec x
              (c * (CatalyticMatching.General.logBudget n + b + L * Nat.log 2 (b + 2))) P
              (CatalyticMatching.Impl.initSt x τ) s' t ∧
            s'.cat = τ ∧ s'.out = [I.value] ∧
            t ≤ n ^ k * 2 ^ (k * (b + L * Nat.log 2 (b + 2))) := by sorry

end CatalyticNC2
