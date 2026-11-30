-- Prove2me | Theorems.hex_14.hex_1c.Thm_Formalism_L2_Th1_E_VAux_phCurve_eq
-- name    : Formalism.L2.Th1.E.VAux.phCurve_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:44:05.959063+00:00
-- url     : https://prove2.me/theorems/141c666b-56e8-5825-af1b-d32b0083a674
-- title:
--   VAux: ph Curve eq
-- statement:
--   The VAux construction uses the ph Curve eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/VIntegral.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/VIntegral.lean#L17-L21

import Definitions.hex_0d.hex_6b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementV
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.VAux
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l])

theorem Formalism.L2.Th1.E.VAux.phCurve_eq :
    Formalism.L2.Th1.D.phCurve (ι L.g₂) (ι L.g₃) (ι (Formalism.L2.Th1.F.s2 L)) = phL l L ι := by sorry
