-- Prove2me | Theorems.hex_1e.hex_34.Thm_Formalism_DivisionValues_dualFrame_scaleFrame
-- name    : Formalism.DivisionValues.dualFrame_scaleFrame
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:28:49.802706+00:00
-- url     : https://prove2.me/theorems/1e342cb5-5a7f-4ac2-b83c-e9aa26a23f49
-- title:
--   Division Values: dual Frame scale Frame
-- statement:
--   The Division Values construction uses the dual Frame scale Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/KappaNormalise.lean#L203-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/KappaNormalise.lean#L203-L211

import Mathlib
import Definitions.hex_88.hex_c9.Def_Formalism_QuotientMetricDivisors_PassageScaleFree
import Definitions.hex_62.hex_13.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DualMu
import Definitions.hex_f6.hex_af.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TheoremDivIneq
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_43.hex_ae.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_KappaNormalise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.DivisionValues.dualFrame_scaleFrame {d : ℕ} (t : InfinitePlace K → ℝ) (ht : ∀ v, 0 < t v)
    (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ) (hX : ∀ v, IsUnit (X v).det) :
    Formalism.HN.dualFrame (scaleFrame t X) =
      fun v => ((Real.sqrt (t v) : ℝ) : ℂ) • Formalism.HN.dualFrame X v := by sorry
