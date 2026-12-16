-- Prove2me | Theorems.hex_14.hex_41.Thm_XYSort_fast_multiplication
-- name    : XYSort.fast_multiplication
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T01:10:42.135041+00:00
-- url     : https://prove2.me/theorems/14413480-aa2d-57e0-ad66-2fa40148b6f2
-- title:
--   Multiplication in $O(l^{1+1/q})$ time on the X+Y word RAM
-- statement:
--   Fix natural numbers $p$ and $q$ with $q>0$. There is a single word RAM program and a constant $C>0$ that work for every $n$ and every bit length $1\le l\le (n+1)^p$. Given two nonnegative integers $x,y<2^l$ in consecutive arrays of $l$ words each, one bit per word with the low bit first, the program writes the $2l$ bits of $xy$ in the following $2l$ words. It halts in at most $C l^{1+1/q}$ instructions and leaves both inputs unchanged.
--
--   Registers $0,1,9$ initially hold $n,l,0$, respectively. The guarantee holds for every choice of the remaining registers, scratch memory, input lists of reals and random tape.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, Appendix A.5. This auxiliary theorem uses a fixed-arity Toom algorithm with an arbitrarily small fixed power loss in place of the cited quasi-linear multiplication bound.

import Definitions.hex_f3.hex_f5.Def_XYMachine
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open XYSort

theorem XYSort.fast_multiplication (p q : ℕ) (hq : 0<q) :
    ∃ (P : Program) (C : ℝ), 0<C ∧
      ∀ n l x y : ℕ, 0<l → l≤(n+1)^p → x<2^l → y<2^l →
        ∀ (r m : ℕ → ℕ), r 0=n → r 1=l → r 9=0 →
          (∀ i<l, m i=x/2^i%2 ∧ m (l+i)=y/2^i%2) →
          ∀ (X Y : Fin n → ℝ) (τ : ℕ → Fin (radix P n)),
            ∃ t : ℕ, (t:ℝ) ≤ C * (l:ℝ)^(((q+1:ℕ):ℝ)/q) ∧
              let s := Nat.rec (motive := fun _ => State) ⟨0,r,m⟩
                (fun i a => step P X Y a (τ i)) t
              halted P s = true ∧ (∀ i < 2*l, s.mem i=m i) ∧
                ∀ i < 2*l, s.mem (2*l+i)=x*y/2^i%2 := by sorry
