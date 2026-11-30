-- Prove2me | Theorems.hex_31.hex_bc.Thm_LindbladStructLearn_Mach_M11_UPD11_run
-- name    : LindbladStructLearn.Mach.M11.UPD11_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:51:52.335985+00:00
-- url     : https://prove2.me/theorems/31bcae50-856f-40ff-980e-1816a5863dad
-- title:
--   One update round of Algorithm 4 on the machine
-- statement:
--   The program runs on the log-cost RAM model of the mission: a state $s$ has integer pointer registers $s.\mathrm{ptrs}$, real registers, an integer memory $s.\mathrm{intMem}$ and a real memory $s.\mathrm{mem}$; complex numbers are stored in two consecutive real cells ($\mathrm{rdC}$ reads them). `Exec2 S s s' m` means that the straight-line/loop statement $S$ runs from $s$ to $s'$ in $m$ steps, and `Runs S s Φ m` means it terminates within $m$ steps in a state satisfying $\Phi$. The context `UCtx k n p t s` records the invariant register contents during the update phase: the problem constants $n,k$, the record base pointer $p$, the time $t$, the lookup tables and the integer record memory (`RecMem`).
--
--   Let $R$ be a state at the start of the update block, with the program constants in their registers, the record base $p\ge36$, intact tables and records, round counter $j$ in integer cell $-1$, the number of rounds $T$ in integer cell $1$, the time $t$ in real cell $1$ and the precisions $\tau,\rho\ge0$ in real cells $-2,-3$. Then `UPD11 k` terminates within $\mathrm{updCost11}(k,K)=10^5(k+1)^2 8^{k+1}(K+1)$ steps in a state $u$ in which the round counter is $j+1$, the precisions are halved ($\tau/2$, $\rho/2$), and for every record $j_r<K$ the backup and estimate cells hold
--   $$x^{\mathrm{new}}_{j_r}=\mathrm{round}_\rho\big(x_{j_r}-\mathrm{Wspec}(Z)_{j_r}\big),\qquad Z_b=\mathrm{Zspec}(t,\tau,t\,x+\ell,\ell,D_b),$$
--   on index records (`xNew`), while the Phase I data, the remaining real cells below $p$, the non-zone integer cells and the low registers are unchanged.
--
--   This is the complete machine implementation of one iteration of Algorithm 4's refinement loop.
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
theorem UPD11_run (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (R : MState) (p : ℤ) (t τ ρ : ℝ) (j T : ℤ)
    (h0 : R.core.ptrs 0 = n) (h10 : R.core.ptrs 10 = 0) (h11 : R.core.ptrs 11 = 1) (h12 : R.core.ptrs 12 = p)
    (h14 : R.core.ptrs 14 = Kc k n) (h18 : R.core.ptrs 18 = 3 * k + 3) (h43 : R.core.ptrs 43 = 3)
    (h45 : R.core.ptrs 45 = 2) (h46 : R.core.ptrs 46 = k) (h47 : R.core.ptrs 47 = 4)
    (htab : A1.Tab R.intMem) (hrec : RecMem n k R.intMem p) (hp : 36 ≤ p)
    (hDn : R.intMem (-2) = Dn k n p) (hRm : R.intMem (-3) = n + k + 6) (htabs : TabsOK k n R.intMem)
    (hj : R.intMem (-1) = j) (hT : R.intMem 1 = T)
    (ht : R.core.mem 1 = t) (hτ : R.core.mem (-2) = τ) (hρ : R.core.mem (-3) = ρ) (hτ0 : 0 ≤ τ)
    (hρ0 : 0 ≤ ρ) :
    ∃ u m, Exec2 (UPD11 k) R u m ∧ m ≤ updCost11 k (Kc k n) ∧
      u.core.ptrs 615 = T ∧ u.core.ptrs 613 = j + 1 ∧ u.intMem (-1) = j + 1 ∧
      u.core.mem (-2) = τ * (1 / 2) ∧ u.core.mem (-3) = ρ * (1 / 2) ∧
      (∀ jr < Kc k n, rdC u (bkC k n p jr) = xNew k n t τ ρ R p jr ∧
        rdC u (recA k p jr + 3 * k + 1) = xNew k n t τ ρ R p jr) ∧
      (∀ w, w ≤ p → (∀ jr < Kc k n, w ≠ bkC k n p jr ∧ w ≠ bkC k n p jr + 1) →
        (∀ jr < Kc k n, ∀ i : ℕ, i < 6 → w ≠ scC k n p jr + i) →
        (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) → w ≠ -2 → w ≠ -3 →
        u.core.mem w = R.core.mem w) ∧
      (∀ jr < Kc k n, u.core.mem (recA k p jr + 1) = R.core.mem (recA k p jr + 1) ∧
        u.core.mem (recA k p jr + 2) = R.core.mem (recA k p jr + 2)) ∧
      (∀ w, ¬ InZones k w → w ≠ -1 → u.intMem w = R.intMem w) ∧
      (∀ q < 400, u.core.ptrs q = R.core.ptrs q) ∧ (∀ q < 400, u.core.regs q = R.core.regs q) := by sorry
end LindbladStructLearn.Mach.M11
