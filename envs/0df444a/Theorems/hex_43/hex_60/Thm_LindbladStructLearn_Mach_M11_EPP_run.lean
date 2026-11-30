-- Prove2me | Theorems.hex_43.hex_60.Thm_LindbladStructLearn_Mach_M11_EPP_run
-- name    : LindbladStructLearn.Mach.M11.EPP_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:47:55.555172+00:00
-- url     : https://prove2.me/theorems/43601634-480d-44f2-aae5-2baef66c1d68
-- title:
--   Computing the restricted Fourier data of one record
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Assume `UCtx k n p t s`, let $j<K$ be an index record ($D_j$ satisfies `isIdxD`) and let registers $410,431$ hold $\mathrm{recA}(k,p,j)$ and $s_j=D_j(0)$. Then `EPP k` terminates within $c_{EP}(k)=10^4(k+1)^2 8^{k+1}$ steps, preserves the context, sets register $432$ to $2^{s_j}$, and for every mask $u<2^{s_j}$ stores in the mask buffer
--   $$\mathrm{mb}(u)=E^{\mathrm{ex}}_{Q_j|_u},\qquad \mathrm{mb}(u)+2=E^{\mathrm{el}}_{Q_j|_u},$$
--   where $E^{e}_{Q|_u}$ (`EPm`) is the data used by the Ursell recursion: $1$ for $u=0$, the stored value of $e$ at the restricted pair when its $P_1$ is not the identity, and $-\sum_{c}\,i^{\epsilon(c)}e(\cdot)$ over the transposed pairs otherwise. Here $\mathrm{ex}$ and $\mathrm{el}$ are the two coefficient vectors held in the records (`exOf`, `elOf`). Only the mask buffer and scratch zones are written.
--
--   This produces the subset data $U\mapsto E_{Q|_U}$ to which the rooted Ursell transform is then applied.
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
open LindbladStructLearn.Rec
open PB
theorem EPP_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t : ℝ) (s : MState) (hU : UCtx k n p t s)
    (j : ℕ) (hj : j < Kc k n) (hidx : isIdxD k (Dseq k n j)) (h410 : s.core.ptrs 410 = recA k p j)
    (h431 : s.core.ptrs 431 = Dseq k n j 0) :
    ∃ s' m, Exec2 (EPP k) s s' m ∧ m ≤ cEP k ∧ UCtx k n p t s' ∧
      s'.core.ptrs 410 = s.core.ptrs 410 ∧ s'.core.ptrs 411 = s.core.ptrs 411 ∧
      s'.core.ptrs 431 = s.core.ptrs 431 ∧ s'.core.ptrs 432 = 2 ^ (Dseq k n j 0) ∧
      (∀ u < 2 ^ (Dseq k n j 0), rdC s' (mbC k n p u) = EPm k n (exOf k n p s) (Dseq k n j) u ∧
        rdC s' (mbC k n p u + 2) = EPm k n (elOf k p s) (Dseq k n j) u) ∧
      (∀ w, (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) := by sorry
end LindbladStructLearn.Mach.M11
