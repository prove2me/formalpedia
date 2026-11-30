-- Prove2me | Theorems.hex_34.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_conj_single_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.conj_single_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:17.188142+00:00
-- url     : https://prove2.me/theorems/34c5a354-51e9-5a97-a9d7-e02a3faeb99c
-- title:
--   TRGap: conj single apply
-- statement:
--   The TRGap construction uses the conj single apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L47-L50

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.conj_single_apply (k : Matrix (Fin n) (Fin n) ℂ) (a i c d : Fin n) :
    (k * Matrix.single a i (1 : ℂ) * kᴴ : Matrix (Fin n) (Fin n) ℂ) c d = k c a * star (k d i) := by sorry
