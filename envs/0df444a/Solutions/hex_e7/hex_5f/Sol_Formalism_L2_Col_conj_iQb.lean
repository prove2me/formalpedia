-- Prove2me | solution 1 for Formalism.L2.Col.conj_iQb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:33.169821+00:00
-- url     : https://prove2.me/submissions/077c6696-c1df-4053-a128-6a992346d867

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_36.hex_eb.Thm_Formalism_L2_Col_conj_sqrt_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ 1 ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution : conjQb ι iQb = -iQb := by
  have h : (conjQb ι iQb) ^ 2 = iQb ^ 2 := by rw [← map_pow, iQb_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact absurd h1 (conj_sqrt_ne ι one_pos iQb_mem)
  · exact h1
end Formalism.L2.Col
