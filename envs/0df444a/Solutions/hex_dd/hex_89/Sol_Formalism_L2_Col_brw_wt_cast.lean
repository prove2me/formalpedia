-- Prove2me | solution 1 for Formalism.L2.Col.brw_wt_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:53:41.152736+00:00
-- url     : https://prove2.me/submissions/889cda62-4527-4635-a80c-5a6e74db72cd

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {κ : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : Fin (κ + 1) → ℤ) : (wt lam : ℝ) = ∑ i, (lam i : ℝ) := by
  unfold wt
  push_cast
  rfl
end Formalism.L2.Col
