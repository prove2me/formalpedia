-- Prove2me | solution 2 for Formalism.MainNotions.N.KillingConditions.WildPf.val_intCast_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:34:25.406102+00:00
-- url     : https://prove2.me/submissions/bee55720-1451-46ab-93b3-b7c40fe9f94c

import Mathlib
import Definitions.hex_ec.hex_12.Def_Lemmata_GeneralBFactRightVersion_Imports
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KillingConditions Formalism.MainNotions.N.KillingConditions.WildPf
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (A : ValuationSubring Ω)
variable {A}
theorem solution (a : ℤ) : A.valuation ((a : ℤ) : Ω) ≤ 1 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
