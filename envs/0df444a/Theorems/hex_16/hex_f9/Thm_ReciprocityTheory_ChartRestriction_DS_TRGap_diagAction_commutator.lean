-- Prove2me | Theorems.hex_16.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_diagAction_commutator
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.diagAction_commutator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:09:38.930654+00:00
-- url     : https://prove2.me/theorems/16f92f7f-aac2-5bc0-9033-186d6fa2fd9d
-- title:
--   TRGap: diag Action commutator
-- statement:
--   The TRGap construction uses the diag Action commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L123-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L123-L140

import Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_78.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBasic
import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.diagAction_commutator {W : Type*} [AddCommGroup W] [Module ℂ W] {E cp cm : Fin n → Fin n → Module.End ℂ W}
    (hE : IsGlRep E) (hC : IsCAR cp cm) (hEC : CommutesCAR E cp cm) (ε : Fin n → Bool)
    (a b c d : Fin n) (hab : ε a = ε b) (hcd : ε c = ε d) :
    diagE ε E cp cm a b * diagE ε E cp cm c d - diagE ε E cp cm c d * diagE ε E cp cm a b =
      (if b = c then diagE ε E cp cm a d else 0) - (if d = a then diagE ε E cp cm c b else 0) := by sorry
