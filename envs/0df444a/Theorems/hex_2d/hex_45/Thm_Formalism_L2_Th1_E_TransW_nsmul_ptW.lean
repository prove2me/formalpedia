-- Prove2me | Theorems.hex_2d.hex_45.Thm_Formalism_L2_Th1_E_TransW_nsmul_ptW
-- name    : Formalism.L2.Th1.E.TransW.nsmul_ptW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:30:01.048347+00:00
-- url     : https://prove2.me/theorems/2d45e3ba-8545-5c8b-aff3-3d7abf0907d6
-- title:
--   Trans W: nsmul pt W
-- statement:
--   The Trans W construction uses the nsmul pt W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/TransW.lean#L120-L123

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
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
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
open Classical

theorem Formalism.L2.Th1.E.TransW.nsmul_ptW (hA : PtWAdd) (hU : Unif l L ι W) (t : ℂ) (N : ℕ) :
    N • ptW l L ι W t = ptW l L ι W ((N : ℂ) * t) := by sorry
