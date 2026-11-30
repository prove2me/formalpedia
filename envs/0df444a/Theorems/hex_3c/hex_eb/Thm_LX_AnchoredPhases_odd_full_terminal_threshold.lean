-- Prove2me | Theorems.hex_3c.hex_eb.Thm_LX_AnchoredPhases_odd_full_terminal_threshold
-- name    : LX.AnchoredPhases.odd_full_terminal_threshold
-- status  : Proved
-- author  : @chaos-ghost
-- created : 2026-11-02T19:27:38.012367+00:00
-- url     : https://prove2.me/theorems/3ceb0dd6-4695-4fe2-a5e8-e9d8188918a8
-- title:
--   Every gap in the terminal half-window is accounted for by a high rank, a controlled exception or a backward source
-- statement:
--   Every gap in the terminal half-window is accounted for by a high rank, a controlled exception or a backward source.
--
--   Let $n>0$ and write $I_n=\mathbb Z/n\mathbb Z$, represented by $0,\ldots,n-1$. The symbol $\operatorname{rep}$ takes a residue to its nonnegative representative and leaves ordinary integers unchanged. Residue sums and differences are cyclic; inequalities use representatives. $\mathfrak S(I_n)$ is the permutation group. Function symbols are written in curried notation; a subscript $\#$ means finite cardinality. An existential $w$ is a finite word in these generators. Natural subtraction is truncated at zero; scalar price expressions and quantities coerced by $\operatorname{rep}$ are read in the integers. The identity permutation is $1$. $h(p,a)=|\{i:q(p,a)(i)<i\}|$ counts its ordinary descending arrows. $R(p,a,t)=B(p,a,t)-t$ is the integer rank surplus. $T(p,h,b)$ means $h(p,b)=h+1$, the head offset differs from $p(b)-b$, $b$ is the last source of that raw offset, $\operatorname{rep}(b)+\operatorname{rep}(-p(b))=\operatorname{rep}(b-p(b))$, and $1\le\operatorname{rep}(b-p(b))\le h+3$. $\mathrm{Desc}(p)=\{i:p(i)<i\}$ denotes descents in representative order. Words use forward rotation $l:i\mapsto i+1$ and adjacent exchange $x=(0\ 1)$; $\operatorname{ev}(w)$ is their ordered product. $q(p,a)(i)=p(i)+a-p(a)$ is the anchored permutation, with arithmetic in the residue circle. $B(p,a,t)=|\{i:\operatorname{rep}(r(p,a,i))<t\}|$ counts offsets below the natural threshold. $r(p,a,i)=p(i)-i-(p(a)-a)$ is the relative cyclic offset.
--
--   The precise quantified assertion, with all its hypotheses, is
--
--   $$
--   \forall  (n : \mathbb N_{>0}) (p : \mathfrak S(I_n)) (a z : I_{n}) (g : \mathbb N), n = 2\, h p a + 3 \to  2 \le  h p a \to  (\forall  (c : I_{n}), h p a \le  h p c) \to  (\neg \exists  w, p\, \operatorname{ev} w = 1 \land  4\, \operatorname{rep}\,w_{\ell} \le  3\, \operatorname{rep}\,n ^{2} - 8\, \operatorname{rep}\,n + 9) \to  (\forall  (b : I_{n}), T p (h p a) b \to  p b - b = p z - z) \to  1 \le  g \to  g \le  h p a + 3 \to  2 \le  R p a \operatorname{rep}\,(-\operatorname{rep}\,g - (p a - a)) \lor  -\operatorname{rep}\,g = p 0 \lor  -\operatorname{rep}\,g = p 0 - 1 \land  h p 0 = h p a \lor  (-\operatorname{rep}\,g = p z - z \land  \exists  b, T p (h p a) b) \lor  \exists  c \in  \operatorname{Desc} p, p c \ne  0 \land  h p c = h p a + 1 \land  p c - c = -\operatorname{rep}\,g
--   $$
--
--   This result is used to constrain the remaining phases or to construct a sorting word with the stated cost.
-- source:
--   https://github.com/snow-ghost/glushkov-lx-lean/blob/8cddcd222b591673dc63475d9d45b9ed5c6eb92c/LX/OddFullTerminalWindow.lean#L11-L95

/-
Adapted from https://github.com/snow-ghost/glushkov-lx-lean at 8cddcd222b591673dc63475d9d45b9ed5c6eb92c.
MIT License

Copyright (c) 2026 S. Uskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Mathlib
import Definitions.hex_f4.hex_61.Def_LX_AnchoredPhases
import Definitions.hex_ef.hex_95.Def_LX_FiniteDescentRank
import Definitions.hex_31.hex_13.Def_LX_MinimumHeightRanks
import Definitions.hex_0f.hex_da.Def_LX_OddPairedHigherPayment
import Definitions.hex_0f.hex_d9.Def_LX_WordMetric

namespace Int
end Int
namespace LX
end LX
namespace LX.AffineScan
end LX.AffineScan
namespace LX.AnchoredPhases
end LX.AnchoredPhases
namespace LX.Core
end LX.Core
namespace LX.Core.AffineLift
end LX.Core.AffineLift
namespace LX.Core.BufferProgram
end LX.Core.BufferProgram
namespace LX.Core.FiniteCoordinates
end LX.Core.FiniteCoordinates
namespace LX.Core.FiniteCuts
end LX.Core.FiniteCuts
namespace LX.Core.FiniteGaps
end LX.Core.FiniteGaps
namespace LX.Core.FiniteWindow
end LX.Core.FiniteWindow
namespace LX.Core.LiftedModel
end LX.Core.LiftedModel
namespace LX.Core.PeriodicBuffer
end LX.Core.PeriodicBuffer
namespace LX.Core.PhysicalModel
end LX.Core.PhysicalModel
namespace LX.Core.PrunedLift
end LX.Core.PrunedLift
namespace LX.Core.RotationWords
end LX.Core.RotationWords
namespace LX.Core.ZeroGap
end LX.Core.ZeroGap
namespace LX.FiniteDropBudget
end LX.FiniteDropBudget
namespace LX.ForwardCarrier
end LX.ForwardCarrier
namespace LX.PairCore
end LX.PairCore
namespace List
end List

namespace LX.AnchoredPhases
end LX.AnchoredPhases
open LX
open LX.AnchoredPhases
open scoped BigOperators Fin.IntCast Fin.NatCast Fin.CommRing
open LX.AffineScan LX.Core.FiniteCuts
variable {n : ℕ} [NeZero n]

theorem LX.AnchoredPhases.odd_full_terminal_threshold (p : State n) (a z : Fin n) (g : ℕ)
    (hn : n=2*height p a+3) (hh : 2 ≤ height p a)
    (hmin : ∀ c,height p a ≤ height p c)
    (hunpaid : ¬ ∃ w : List Letter,p*eval w=1 ∧
      4*(w.length : ℤ) ≤ 3*(n : ℤ)^2-8*n+9)
    (hz : ∀ b,HigherAlignedTerminal p (height p a) b → p b-b=p z-z)
    (hg1 : 1 ≤ g) (hg2 : g ≤ height p a+3) :
    2 ≤ rankSurplus p a (-(g : Fin n)-(p a-a)).val ∨
      -(g : Fin n)=p 0 ∨ (-(g : Fin n)=p 0-1 ∧ height p 0=height p a) ∨
      (-(g : Fin n)=p z-z ∧ ∃ b,HigherAlignedTerminal p (height p a) b) ∨
      ∃ c : Fin n,c ∈ descendingPositions p ∧ p c ≠ 0 ∧
        height p c=height p a+1 ∧ p c-c= -(g : Fin n) := by sorry
