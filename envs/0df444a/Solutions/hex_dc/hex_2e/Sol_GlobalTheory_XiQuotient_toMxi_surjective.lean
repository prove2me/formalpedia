-- Prove2me | solution 1 for GlobalTheory.XiQuotient.toMxi_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:00:16.398537+00:00
-- url     : https://prove2.me/submissions/0ed63d0f-35c1-4ce7-abc2-2142063ad824

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.XiQuotient
theorem _root_.solution (a : ℤ) : Function.Surjective (toMxi AI a) := by
  rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
  exact ⟨x, rfl⟩
end GlobalTheory.XiQuotient
