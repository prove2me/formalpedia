-- Prove2me | Theorems.hex_46.hex_48.Thm_GlobalTheory_ThK_SoPolSplit_sch_sum_apply
-- name    : GlobalTheory.ThK.SoPolSplit.sch_sum_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:00.603223+00:00
-- url     : https://prove2.me/theorems/464880a1-4223-5b12-af37-4f46760ab5b6
-- title:
--   So Pol Split: sch sum apply
-- statement:
--   The So Pol Split construction uses the sch sum apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L105-L110

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SoPolSplit
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThK.SoPolSplit.sch_sum_apply {κ : Type} [Fintype κ] {ι : Type} (s : Finset ι) (g : ι → SInf F κ) (y : κ → mixedEmbedding.mixedSpace F) :
    (∑ i ∈ s, g i) y = ∑ i ∈ s, g i y := by sorry
