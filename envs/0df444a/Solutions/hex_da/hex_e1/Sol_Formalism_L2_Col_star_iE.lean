-- Prove2me | solution 1 for Formalism.L2.Col.star_iE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:44.42416+00:00
-- url     : https://prove2.me/submissions/1df8ffd1-8782-44f2-8fa2-46a2febe7b7c

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_e7.hex_5f.Thm_Formalism_L2_Col_conj_iQb
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_50.hex_d0.Thm_Formalism_L2_DIV_sqrts_sub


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
theorem _root_.solution : star (iE ι LL hE) = -iE ι LL hE := by
  have h : cLL ι (KQ 1) (⟨iQb, sqrts_sub _ iQb_mem⟩ : KQ 1) = -(⟨iQb, sqrts_sub _ iQb_mem⟩ : KQ 1) :=
    Subtype.val_injective ((cLL_coe ι (KQ 1) _).trans (conj_iQb ι))
  exact h
end Formalism.L2.Col
