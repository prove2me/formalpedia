-- Prove2me | Theorems.hex_1d.hex_cc.Thm_Formalism_L2_Col_quad_ext
-- name    : Formalism.L2.Col.quad_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:35:40.337103+00:00
-- url     : https://prove2.me/theorems/1dccea6c-50e0-5ca8-a05d-95f365ec0f2e
-- title:
--   Col: quad ext
-- statement:
--   The Col construction uses the quad ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseInst.lean#L62-L71

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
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

theorem Formalism.L2.Col.quad_ext {w : Qb} (hw : w ∈ sqrts (-(d : ℤ))) (s s' : KQ d →ₐ[ℚ] Qb)
    (h : s ⟨w, sqrts_sub _ hw⟩ = s' ⟨w, sqrts_sub _ hw⟩) : s = s' := by sorry
