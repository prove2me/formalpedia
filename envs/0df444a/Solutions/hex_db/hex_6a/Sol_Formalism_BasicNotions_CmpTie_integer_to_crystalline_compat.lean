-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.integer_to_crystalline_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:27.612681+00:00
-- url     : https://prove2.me/submissions/c430fe31-d920-4a79-a1ed-49cd61ef2139

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Theorems.hex_26.hex_79.Thm_Formalism_BasicNotions_CmpTie_zB_eq
import Theorems.hex_c0.hex_5f.Thm_Cmp6_compat_native
import Theorems.hex_57.hex_a1.Thm_Formalism_BasicNotions_CmpTie_Compat_zB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
set_option maxRecDepth 20000
namespace Formalism.BasicNotions.CmpTie
theorem _root_.solution : ∀ z : ℤ_[l], equivCrystalline l (Per.zB l z) = Per6.zB l z := by
  intro z
  show Cmp6.cBc l (Per.zB l z) = _
  rw [zB_eq]
  exact (Cmp6.compat_native l).1 z
end Formalism.BasicNotions.CmpTie
