-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lp_mem_Eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:30:27.373064+00:00
-- url     : https://prove2.me/submissions/fdf1ba86-ceef-402a-8b79-aea8fbd2aaa2

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K N : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N]
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (D : ℕ → Fin q → Fin q → Module.End K N) (j : ℕ) (κ : ℕ → Fin q → ℕ) (z : N) :
    z ∈ Eig D j κ ↔ ∀ i ≤ j, casOp (D i) z = ((casVal (κ i) : ℤ) : K) • z := by
  unfold Eig
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
end Formalism.CohomologicalDescent.LP
