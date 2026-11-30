-- Prove2me | Theorems.hex_1a.hex_7b.Thm_LindbladStructLearn_Mach_B_DFS_main
-- name    : LindbladStructLearn.Mach.B.DFS_main
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:21:28.247596+00:00
-- url     : https://prove2.me/theorems/1a7b6894-0684-4968-9258-e5ffa3c471dd
-- title:
--   Cluster search computes the truncated expansion
-- statement:
--   For a root record $r_A$ and active record list $S$ satisfying the layout hypotheses `DH`, the search `DFS` terminates within the stated budget, preserves memory below the scratch region, and leaves in registers 700/701
--   $$\mathrm{cpx}(r_{700},r_{701})=T_m\big(P;\,\{Q_q\}_{q\in S},\,z\big),$$
--   the order-$m$ truncated cluster expansion of $\mathrm{tr}(\sigma_Pe^{\sum_q z_qQ_q})/\mathrm{tr}(e^{\sum_qz_qQ_q})$.
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ sval Wt Tm recP)
theorem DFS_main {s : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s n k d m rA SC SB LCb NLb W STK β S) :
    Runs DFS s (fun u => u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ DFSp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ DFSr → u.core.regs q = s.core.regs q) ∧
      (∀ a, a < LCb → u.intMem a = s.intMem a) ∧ (∀ a, a < W → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 700) (u.core.regs 701) =
        Tm (recP (n := n) s.intMem k rA) (recP s.intMem k) (zF s.core.mem k β) m S.toFinset)
      (NEWLc k d m + 14 * frameS k d m + 100 + (2 * (3 * (k * d + 2)) ^ m * (STEPb k d m + 2) + 1)) := by sorry
end LindbladStructLearn.Mach.B
