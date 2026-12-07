-- Prove2me | Theorems.hex_09.hex_67.Thm_P2M_GlobalTheory_ThK_PlaneCo_incM_mulVec___inr_de42cfeb42eb
-- name    : P2M_GlobalTheory_ThK_PlaneCo_incM_mulVec___inr_de42cfeb42eb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:10.340982+00:00
-- url     : https://prove2.me/theorems/0967fa3c-4832-5afd-a8f3-2cd720e489f3
-- title:
--   P2 M Global Theory Th K Plane Co inc M mul Vec   inr de42cfeb42eb: P2 M Global Theory Th K Plane Co inc M mul Vec   inr de42cfeb42eb
-- statement:
--   The P2 M Global Theory Th K Plane Co inc M mul Vec   inr de42cfeb42eb construction uses the P2 M Global Theory Th K Plane Co inc M mul Vec   inr de42cfeb42eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRingEmbeddingRows.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedRingEmbeddingRows.lean#L56-L62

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

theorem P2M_GlobalTheory_ThK_PlaneCo_incM_mulVec___inr_de42cfeb42eb {n n₁ : ℕ} (H : Plane E n n₁) (y : Fin n₁ → AE F E) (t : Fin 2) :
    (incM F (planeCoef H) *ᵥ (incM F H.ι *ᵥ y)) (.inr t) = 0 := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«incM_mulVec_ι_inr» := P2M_GlobalTheory_ThK_PlaneCo_incM_mulVec___inr_de42cfeb42eb
