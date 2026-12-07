-- Prove2me | Theorems.hex_20.hex_ee.Thm_P2M_GlobalTheory_ThK_PlaneCo_planeCoef_mul___inr_1514625e8de9
-- name    : P2M_GlobalTheory_ThK_PlaneCo_planeCoef_mul___inr_1514625e8de9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:39.415754+00:00
-- url     : https://prove2.me/theorems/20ee5643-27c2-5b47-9a32-e94709dccd50
-- title:
--   P2 M Global Theory Th K Plane Co plane Coef mul   inr 1514625e8de9: P2 M Global Theory Th K Plane Co plane Coef mul   inr 1514625e8de9
-- statement:
--   The P2 M Global Theory Th K Plane Co plane Coef mul   inr 1514625e8de9 construction uses the P2 M Global Theory Th K Plane Co plane Coef mul   inr 1514625e8de9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRingEmbeddingRows.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRingEmbeddingRows.lean#L35-L39

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_PlaneCo_planeCoef_mul___inr_1514625e8de9 {n n₁ : ℕ} (H : Plane E n n₁) (t : Fin 2) (j : Fin n₁) :
    (planeCoef H * H.ι) (.inr t) j = 0 := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«planeCoef_mul_ι_inr» := P2M_GlobalTheory_ThK_PlaneCo_planeCoef_mul___inr_1514625e8de9
