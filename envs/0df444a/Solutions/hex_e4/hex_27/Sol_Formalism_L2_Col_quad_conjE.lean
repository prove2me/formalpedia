-- Prove2me | solution 1 for Formalism.L2.Col.quad_conjE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:33:34.588488+00:00
-- url     : https://prove2.me/submissions/8bac50de-f519-4424-afe5-9f6984b16af6

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_d8.hex_be.Thm_Formalism_L2_DIV_exists_ext
import Theorems.hex_8b.hex_b2.Thm_Formalism_L2_DIV_sqLeCm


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
variable (d : ℕ) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ d ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (φ : KQ d →+* ℂ) (x : KQ d) : φ (cLL ι (KQ d) x) = starRingEnd ℂ (φ x) := by
  obtain ⟨τ, hτ⟩ := exists_ext ι (KQ d) φ
  calc φ (cLL ι (KQ d) x) = τ ((cLL ι (KQ d) x : KQ d) : Qb) := (hτ _).symm
    _ = τ (conjQb ι x) := congrArg τ (cLL_coe ι (KQ d) x)
    _ = starRingEnd ℂ (τ x) := sqLeCm ι _ x.2 τ
    _ = starRingEnd ℂ (φ x) := congrArg _ (hτ x)
end Formalism.L2.Col
