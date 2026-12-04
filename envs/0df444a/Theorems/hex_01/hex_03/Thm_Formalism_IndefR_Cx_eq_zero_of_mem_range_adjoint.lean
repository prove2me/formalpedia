-- Prove2me | Theorems.hex_01.hex_03.Thm_Formalism_IndefR_Cx_eq_zero_of_mem_range_adjoint
-- name    : Formalism.IndefR.Cx.eq_zero_of_mem_range_adjoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:25:30.365576+00:00
-- url     : https://prove2.me/theorems/010314c9-ee6d-5374-a21b-f98aa9fe433a
-- title:
--   Cx: eq zero of mem range adjoint
-- statement:
--   The Cx construction uses the eq zero of mem range adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfMemRangeAdjoint.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EqZeroOfMemRangeAdjoint.lean#L16-L22

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.IndefR.Cx.eq_zero_of_mem_range_adjoint {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (T : E →ₗ[ℂ] F) {w : E}
    (hw : w ∈ LinearMap.range (LinearMap.adjoint T)) (h : T w = 0) : w = 0 := by sorry
