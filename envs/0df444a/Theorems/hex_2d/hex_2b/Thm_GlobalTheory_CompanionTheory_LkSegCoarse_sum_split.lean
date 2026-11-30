-- Prove2me | Theorems.hex_2d.hex_2b.Thm_GlobalTheory_CompanionTheory_LkSegCoarse_sum_split
-- name    : GlobalTheory.CompanionTheory.LkSegCoarse.sum_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:23:34.063888+00:00
-- url     : https://prove2.me/theorems/2d2b5aa5-a1c7-52c3-9419-daa17ccb4951
-- title:
--   Lk Seg Coarse: sum split
-- statement:
--   The Lk Seg Coarse construction uses the sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/ConcatApplyEquiv.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/ConcatApplyEquiv.lean#L27-L43

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_a1.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_ConcatApplyEquiv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LkSegCoarse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LkSegCoarse.sum_split {s : ℕ} (c : Fin s → ℕ) (a : Fin s) :
    ∑ b, c b = (∑ t : Fin a, c (Fin.castLE a.2.le t)) + c a + ∑ b ∈ Finset.univ.filter (fun b => a < b), c b := by sorry
