-- Prove2me | Theorems.hex_0d.hex_88.Thm_Formalism_MainNotions_LemmaBAlt_oS_top
-- name    : Formalism.MainNotions.LemmaBAlt.oS_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:51:06.841958+00:00
-- url     : https://prove2.me/theorems/0d888484-4edb-580a-978e-12491b604fbf
-- title:
--   Lemma BAlt: o S top
-- statement:
--   The Lemma BAlt construction uses the o S top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColStepFactor.lean#L67-L72

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.oS_top (p : ℕ) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (z : ℤ) :
    oS p pos mu c N z = oc (fun i => p ^ (z - pos i).toNat) mu c := by sorry
