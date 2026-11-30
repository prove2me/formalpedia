-- Prove2me | Theorems.hex_03.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tensorForm_diagAction_adjoint
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.tensorForm_diagAction_adjoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:09:37.365216+00:00
-- url     : https://prove2.me/theorems/03ff8e21-bc1c-585f-a650-a8bc05a45a14
-- title:
--   TRGap: tensor Form diag Action adjoint
-- statement:
--   The TRGap construction uses the tensor Form diag Action adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L204-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/MemTensorFockOfCoeffs.lean#L204-L208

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
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.tensorForm_diagAction_adjoint {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} (hU : IsInfUnitary ε E)
    {a b : Fin n} (hab : ε a = ε b) (y y' : TensorProduct ℂ M (Fock n)) :
    tform (diagE ε (eT E) cpT cmT a b y) y' = tform y (diagE ε (eT E) cpT cmT b a y') := by sorry
