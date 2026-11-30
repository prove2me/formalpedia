-- Prove2me | Theorems.hex_0e.hex_2b.Thm_Formalism_L2_Th1_E_AnaSysW_transC
-- name    : Formalism.L2.Th1.E.AnaSysW.transC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:08.346408+00:00
-- url     : https://prove2.me/theorems/0e2b48c7-f3dc-57c4-8756-80ecbdecea68
-- title:
--   Ana Sys W: trans C
-- statement:
--   The Ana Sys W construction uses the trans C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean#L409-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean#L409-L423

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_63.hex_d8.Thm_Formalism_L2_Th1_E_AnaSys_transC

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
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
open F.TaylorWp
variable (L : PeriodPair) (V : WeierstrassCurve ℂ) (t : ℂ)
variable {L V}

theorem Formalism.L2.Th1.E.AnaSysW.transC (h2 : A.g₂ V = L.g₂) (h3 : A.g₃ V = L.g₃) (ht : t ∉ L.lattice) :
    (A.xPlus V (xf L V t 0) (yf L V t 0)).subst (A.expSer V) = F.taylor0 (xf L V t) := by sorry
