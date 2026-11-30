-- Prove2me | Theorems.hex_44.hex_c4.Thm_Formalism_MainNotions_DIV_Proofs_QuadraticNormBounds_count_isBigO
-- name    : Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.count_isBigO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:11.569936+00:00
-- url     : https://prove2.me/theorems/44c41ccb-5809-5dba-afea-0f1a2a7741cc
-- title:
--   Quadratic Norm Bounds: count is Big O
-- statement:
--   The Quadratic Norm Bounds construction uses the count is Big O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/SummableAbsNormRpow.lean#L51-L64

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

theorem Formalism.MainNotions.DIV.Proofs.QuadraticNormBounds.count_isBigO :
    (fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // (Ideal.absNorm I : ℝ) ≤ n} : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by sorry
