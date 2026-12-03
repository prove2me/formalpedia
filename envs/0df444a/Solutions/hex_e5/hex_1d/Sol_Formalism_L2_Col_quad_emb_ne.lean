-- Prove2me | solution 1 for Formalism.L2.Col.quad_emb_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:51:05.106689+00:00
-- url     : https://prove2.me/submissions/622ded10-ab80-4006-a76b-4b14344e4cf8

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_7c.hex_00.Thm_Formalism_L2_Col_quadInc_val
import Theorems.hex_36.hex_eb.Thm_Formalism_L2_Col_conj_sqrt_ne
import Theorems.hex_d1.hex_88.Thm_Formalism_L2_DIV_exists_sqrt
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
variable (d : ℕ) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ d ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution (hd : 0 < d) (h : ∀ x : KQ d, quadInc d ι LL hE x = quadInc d ι LL hE (cLL ι (KQ d) x)) : False := by
  obtain ⟨w, hw⟩ := exists_sqrt (-(d : ℤ))
  apply conj_sqrt_ne ι hd hw
  have h1 := congrArg (CoF.val ι LL) (h ⟨w, sqrts_sub _ hw⟩)
  exact ((cLL_coe ι (KQ d) ⟨w, sqrts_sub _ hw⟩).symm.trans (quadInc_val d ι LL hE _).symm).trans
    (h1.symm.trans (quadInc_val d ι LL hE _))
end Formalism.L2.Col
