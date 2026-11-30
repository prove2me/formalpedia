-- Prove2me | Theorems.hex_1d.hex_31.Thm_LindbladStructLearn_Supplement_gibbsChannel_isChannel
-- name    : LindbladStructLearn.Supplement.gibbsChannel_isChannel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:33:50.744871+00:00
-- url     : https://prove2.me/theorems/1d311eab-9293-543a-9787-448631500f86
-- title:
--   The Gibbs replacement map is a quantum channel
-- statement:
--   For an anti-Hermitian coefficient vector ($\mathrm{Re}\,\lambda_P=0$, so $H=i\sum_P\lambda_P\sigma_P$ is Hermitian), the replacement map $\rho\mapsto\mathrm{tr}(\rho)\,\rho_\beta$ with $\rho_\beta=e^{-\beta H}/\mathrm{tr}\,e^{-\beta H}$ is completely positive and trace preserving.
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Supplement
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement.H513 Matrix
theorem gibbsChannel_isChannel {n : ℕ} {k : ℕ} (β : ℝ) (lam : HIdx n k → ℂ) (hlam : ∀ P, (lam P).re = 0) :
    IsChannel (gibbsChannel β lam) := by sorry
end LindbladStructLearn.Supplement
