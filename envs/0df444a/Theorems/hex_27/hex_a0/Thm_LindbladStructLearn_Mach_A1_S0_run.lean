-- Prove2me | Theorems.hex_27.hex_a0.Thm_LindbladStructLearn_Mach_A1_S0_run
-- name    : LindbladStructLearn.Mach.A1.S0_run
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T02:44:13.10833+00:00
-- url     : https://prove2.me/theorems/27a0fcb6-7605-4719-ad6c-c992b4fea706
-- title:
--   Initialisation run
-- statement:
--   From the input configuration `alg1Input n M ε δ`, the learner `prog k` runs deterministically for exactly $71$ steps. It reaches the post-initialisation state `st0` with the program counter at $71$, the start of the sampling block.
--
--   **Formalization Note** This is an auxiliary verification lemma for the learner program `prog k` defined in `Definitions.Def_LindbladStructLearn_Alg1Learner` (the witness for Lemma 2.10). States are learner-machine configurations `MState`; `ptrs`, `regs`, `intMem`, `core.mem` are its pointer registers, real registers, integer memory and real memory.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358 (held version, sha256 0af12079…2eb52e), Algorithm 1 (p.17) and Lemma 2.10 (p.18). Auxiliary lemma in the verification of the learner program `prog k` for Lemma 2.10.

import Mathlib
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Definitions.hex_f9.hex_c1.Def_LindbladStructLearn_Admissible
import Definitions.hex_05.hex_2b.Def_LindbladStructLearn_Reach
import Definitions.hex_54.hex_e8.Def_LindbladStructLearn_mass
import Definitions.hex_ef.hex_86.Def_LindbladStructLearn_Halted
import Definitions.hex_22.hex_fb.Def_LindbladStructLearn_decode
import Definitions.hex_5e.hex_0a.Def_LindbladStructLearn_alg1Input
import Definitions.hex_d5.hex_51.Def_LindbladStructLearn_IsChannel
import Definitions.hex_32.hex_65.Def_LindbladStructLearn_locFourier
import Definitions.hex_7c.hex_c8.Def_LindbladStructLearn_pairSupport
import Definitions.hex_3b.hex_85.Def_LindbladStructLearn_alg1Sample
import Definitions.hex_3a.hex_46.Def_LindbladStructLearn_Alg1Learner

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
theorem S0_run (k n M : ℕ) (ε δ : ℝ) :
    DetRun (prog k) 71 (alg1Input n M ε δ) (setpc (st0 k n M ε δ) 71) := by sorry
end LindbladStructLearn.Mach.A1
