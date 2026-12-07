-- Prove2me | Theorems.hex_00.hex_be.Thm_P2M_GlobalTheory_ThK_PlaneCo_BlockRead_planeCoef_mul___73c3fce15d17
-- name    : P2M_GlobalTheory_ThK_PlaneCo_BlockRead_planeCoef_mul___73c3fce15d17
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:40:59.144899+00:00
-- url     : https://prove2.me/theorems/00be3e3e-3a89-5eb5-9968-f587461c8b0a
-- title:
--   P2 M Global Theory Th K Plane Co Block Read plane Coef mul   73c3fce15d17: P2 M Global Theory Th K Plane Co Block Read plane Coef mul   73c3fce15d17
-- statement:
--   The P2 M Global Theory Th K Plane Co Block Read plane Coef mul   73c3fce15d17 construction uses the P2 M Global Theory Th K Plane Co Block Read plane Coef mul   73c3fce15d17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRestriction.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRestriction.lean#L46-L51

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRestriction
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.BlockRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_PlaneCo_BlockRead_planeCoef_mul___73c3fce15d17 {n n₁ : ℕ} (H : Plane E n n₁) (hr : n₁ + 2 = n)
    (hs : Function.Surjective (planeMat H).mulVec) :
    planeCoef H * H.ι = (1 : Matrix (Fin n₁ ⊕ Fin 2) (Fin n₁ ⊕ Fin 2) E).submatrix id Sum.inl := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«BlockRead».«planeCoef_mul_ι» := P2M_GlobalTheory_ThK_PlaneCo_BlockRead_planeCoef_mul___73c3fce15d17
