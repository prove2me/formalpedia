-- Prove2me | Theorems.hex_3d.hex_03.Thm_Formalism_MainNotions_J_family_logDerivative_regulator_bound
-- name    : Formalism.MainNotions.J.family_logDerivative_regulator_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:21.139412+00:00
-- url     : https://prove2.me/theorems/3d03241d-55d4-5aa2-aab5-3c24d14f61d5
-- title:
--   J: family log Derivative regulator bound
-- statement:
--   The J construction uses the family log Derivative regulator bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLf.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLf.lean#L54-L65

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV

theorem Formalism.MainNotions.J.family_logDerivative_regulator_bound {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps ∧ 1 ≤ (Fm.D x i).host.rdE) :
    LocalQuadraticParts.PeriodFamily' Fm := by sorry
