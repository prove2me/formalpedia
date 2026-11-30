-- Prove2me | Theorems.hex_44.hex_55.Thm_LindbladStructLearn_Mach_M11_start_main11
-- name    : LindbladStructLearn.Mach.M11.start_main11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:55:49.687187+00:00
-- url     : https://prove2.me/theorems/445567e3-5cf9-4bd2-badc-d438dc9dcadf
-- title:
--   Start-up of the program in the main case
-- statement:
--   Let $0<\varepsilon<g$ and $d\ge1$. Starting from the initial state on input $(n,d,g,\varepsilon,\delta)$, the program `prog11 k` runs deterministically for $m\le 50+10\,T_{11}(g,\varepsilon)$ steps to a state $x$ placed at the entry of the Phase I preparation code, with no output, no experiments yet, the integer memory holding exactly $n$ at address $0$ and $T=T_{11}(g,\varepsilon)=\lceil\log_2(g/\varepsilon)\rceil$ at address $1$, and the real memory holding
--   $$t=c_0/g,\qquad \eta=\eta_{11}(k,g,\varepsilon,d)=\frac gd\,2^{-T}\,\frac1{C_1c_0},\qquad \delta$$
--   in cells $1,2,3$; the work used so far equals $m$.
--
--   This computes the parameters of Algorithm 4 ($t$, the target accuracy $t\eta$ of Phase I and the number of rounds) from the input.
--
--   **Formalization Note** This lemma is one step of the machine-level proof of Theorem 1.1 for the program `prog11 k`, which implements Algorithm 4 with the rooted-Ursell error map `FKhat`. The machine model (`MState`, `Exec2`, `Runs`, `DetRun`, `Reach`, `mass`, `wexp`), the program and its memory layout (record addresses `recA`, scratch cells `scC`, mask buffer `mbC`, backup cells `bkC`) and the specification functions are defined in `Definitions.Def_LindbladStructLearn_Learner11` and the definition files it imports. Throughout, a record index $j<K=K_c(k,n)$ enumerates digit vectors $D_j$ (`Dseq`) that encode Pauli pairs $Q_j=$ `pairOf` $D_j$ of support size at most $k$; `isIdxD` singles out the records that encode an index pair ($Q_{j,1}\neq I$).
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Theorem 1.1 and Algorithm 4 (Section 5), implemented on the mission's log-cost RAM model; corrected via the rooted Ursell transform (see the mission discussion)

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
theorem start_main11 (k n d : ℕ) (g ε δ : ℝ) (hε : 0 < ε) (hg : ε < g) (hd : 1 ≤ d) :
    ∃ m x, DetRun (prog11 k) m (s11 n d g ε δ) (setpc x (aPRE k)) ∧ m ≤ 50 + 10 * T11 g ε ∧
      x.output = none ∧ x.durations = [] ∧ x.core.ptrs 10 = 0 ∧
      x.intMem = (fun z => if z = 0 then (n : ℤ) else if z = 1 then (T11 g ε : ℤ) else 0) ∧
      x.core.mem 1 = c0K11 k / g ∧ x.core.mem 2 = eta11 k g ε d ∧ x.core.mem 3 = δ ∧ x.work = m := by sorry
end LindbladStructLearn.Mach.M11
