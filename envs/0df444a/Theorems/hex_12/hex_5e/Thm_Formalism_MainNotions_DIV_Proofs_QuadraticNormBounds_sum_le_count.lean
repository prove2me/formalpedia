-- Prove2me | Theorems.hex_12.hex_5e.Thm_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds_sum_le_count
-- name    : Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.sum_le_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:17.391421+00:00
-- url     : https://prove2.me/theorems/125e40ef-ed6f-57ff-a501-e0eb347f1d2f
-- title:
--   Quadratic Norm Bounds: sum le count
-- statement:
--   The Quadratic Norm Bounds construction uses the sum le count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L19-L49

import Mathlib
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology Asymptotics
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds
variable (K : Type) [Field K] [NumberField K]

theorem Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.sum_le_count (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} : ℝ) ≤
      (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ n} : ℝ) := by sorry
