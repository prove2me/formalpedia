-- Prove2me | Theorems.hex_3e.hex_8c.Thm_Formalism_L2_Th1_E_AnaSysW_prod_notMem
-- name    : Formalism.L2.Th1.E.AnaSysW.prod_notMem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:51:32.824214+00:00
-- url     : https://prove2.me/theorems/3e8ce86b-5ad5-4285-bba3-4b66435c36d9
-- title:
--   Ana Sys W: prod not Mem
-- statement:
--   The Ana Sys W construction uses the prod not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean#L448-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean#L448-L470

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_a1.hex_61.Thm_Formalism_L2_Th1_E_AnaSys_prod_notMem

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

theorem Formalism.L2.Th1.E.AnaSysW.prod_notMem (hU : Unif l L ι W) (P Q : ℂ) (hQ : Q ∉ L.lattice) (hP : P ∉ L.lattice) :
    X ^ 2 * (gW l L ι W (P + Q) * gW l L ι W (P - Q)) =
      C (constantCoeff (gW l L ι W Q) ^ 2) *
        (C (px W (ptW l L ι W Q)) * X ^ 2 - x2 W (ptW l L ι W P)) * gW l L ι W P ^ 2 := by sorry
