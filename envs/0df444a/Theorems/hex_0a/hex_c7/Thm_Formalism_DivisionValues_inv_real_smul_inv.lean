-- Prove2me | Theorems.hex_0a.hex_c7.Thm_Formalism_DivisionValues_inv_real_smul_inv
-- name    : Formalism.DivisionValues.inv_real_smul_inv
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:23:01.051972+00:00
-- url     : https://prove2.me/theorems/0ac7f05a-fcd5-4f70-be62-1df0522f0ea9
-- title:
--   Division Values: inv real smul inv
-- statement:
--   The Division Values construction uses the inv real smul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/KappaNormalise.lean#L181-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/KappaNormalise.lean#L181-L187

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

theorem Formalism.DivisionValues.inv_real_smul_inv {d : ℕ} (s : ℝ) (hs : 0 < s) (A : Matrix (Fin d) (Fin d) ℂ) (hA : IsUnit A.det) :
    (((s : ℝ) : ℂ) • A)⁻¹ = ((s⁻¹ : ℝ) : ℂ) • A⁻¹ := by sorry
