-- Prove2me | solution 1 for Formalism.L2.Col.conj_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:59:37.548943+00:00
-- url     : https://prove2.me/submissions/b83eda78-7af2-49d7-8a13-bc4d0dd9890a

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_01.hex_f4.Thm_Formalism_L2_Col_conjO_conjO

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
variable (X : Fields)
namespace Formalism.L2.Col
theorem _root_.solution {π : 𝓞 X.E} {p : ℕ} (h : π * X.conjO π = (p : 𝓞 X.E)) :
    X.conjO π * X.conjO (X.conjO π) = (p : 𝓞 X.E) := by
  rw [conjO_conjO, mul_comm, h]
end Formalism.L2.Col
