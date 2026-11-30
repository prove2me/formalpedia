-- Prove2me | Theorems.hex_44.hex_df.Thm_LindbladStructLearn_Mach_M11_PASS2_run
-- name    : LindbladStructLearn.Mach.M11.PASS2_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:49:42.669383+00:00
-- url     : https://prove2.me/theorems/44dfd796-ec4a-42da-aea8-e66b27f99472
-- title:
--   Second update pass: the rounded Ursell error map at every record
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Assume `UCtx k n p t s`, let the real cell $-2$ hold a rounding precision $\tau\ge0$. Then `PASS2 k` terminates within $c_{P2}(k)(K+1)$ steps, preserves the context, and for every record $j<K$ writes into the scratch cell $\mathrm{sc}(j)+2$ the value
--   $$Z_j=\mathrm{Zspec}(t,\tau,\mathrm{ex},\mathrm{el},D_j)=\mathrm{round}_\tau\!\Big(\frac{\mathrm{urs}(E^{\mathrm{ex}})(S_{Q_j})-\mathrm{urs}(E^{\mathrm{el}})(S_{Q_j})}{t}\Big)$$
--   for index records (and $0$ otherwise), where $\mathrm{urs}$ is the rooted Ursell transform `KUm` over the $2^{s_j}$ subsets of the support. Only the scratch cells, the mask buffer and scratch zones are written.
--
--   This is the machine computation of the rounded error map $\mathrm{round}_\tau(\widehat F_K(t,\mathrm{ex},\mathrm{el}))$ of Algorithm 4.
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
theorem PASS2_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (p : ℤ) (t τ : ℝ) (s : MState) (hU : UCtx k n p t s)
    (hτ : s.core.mem (-2) = τ) (hτ0 : 0 ≤ τ) :
    ∃ s' m, Exec2 (PASS2 k) s s' m ∧ m ≤ cP2 k * (Kc k n + 1) ∧ UCtx k n p t s' ∧
      (∀ j < Kc k n, rdC s' (scC k n p j + 2) = Zspec k n t τ (exOf k n p s) (elOf k p s) (Dseq k n j)) ∧
      (∀ w, (∀ j < Kc k n, w ≠ scC k n p j + 2 ∧ w ≠ scC k n p j + 3) →
        (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → s'.core.mem w = s.core.mem w) ∧
      (∀ w, ¬ InZones k w → s'.intMem w = s.intMem w) ∧
      (∀ q < 400, s'.core.ptrs q = s.core.ptrs q) ∧ (∀ q < 400, s'.core.regs q = s.core.regs q) := by sorry
end LindbladStructLearn.Mach.M11
