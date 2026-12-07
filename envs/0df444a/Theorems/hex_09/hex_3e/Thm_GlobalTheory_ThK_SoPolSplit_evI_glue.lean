-- Prove2me | Theorems.hex_09.hex_3e.Thm_GlobalTheory_ThK_SoPolSplit_evI_glue
-- name    : GlobalTheory.ThK.SoPolSplit.evI_glue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:38.200348+00:00
-- url     : https://prove2.me/theorems/093ef7f1-542e-5c44-8c9d-a69cbf8c0791
-- title:
--   So Pol Split: ev I glue
-- statement:
--   The So Pol Split construction uses the ev I glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedDataTensorDecomposition.lean#L64-L67

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataTensorDecomposition
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue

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

theorem GlobalTheory.ThK.SoPolSplit.evI_glue {κ : Type} (a : κ → mixedEmbedding.mixedSpace F) (y : κ → AF F) :
    (fun i => evI F (glue a y i)) = a := by sorry
