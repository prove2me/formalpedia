-- Prove2me | Theorems.hex_06.hex_61.Thm_P2M_GlobalTheory_ThK_PlaneCo_LatDec_coef___54615dc814a5
-- name    : P2M_GlobalTheory_ThK_PlaneCo_LatDec_coef___54615dc814a5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:27:58.133776+00:00
-- url     : https://prove2.me/theorems/06613435-4c81-5b29-939c-32ae4e99d067
-- title:
--   P2 M Global Theory Th K Plane Co Lat Dec coef   54615dc814a5: P2 M Global Theory Th K Plane Co Lat Dec coef   54615dc814a5
-- statement:
--   The P2 M Global Theory Th K Plane Co Lat Dec coef   54615dc814a5 construction uses the P2 M Global Theory Th K Plane Co Lat Dec coef   54615dc814a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInvariantPlaneTransform.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeInvariantPlaneTransform.lean#L37-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRestriction
import Definitions.hex_da.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedRingEmbeddingRows
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantPlaneTransform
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.LatDec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_PlaneCo_LatDec_coef___54615dc814a5 {n n₁ : ℕ} (H : Plane E n n₁) (u : Fin n₁ → E) (t : Fin 2) :
    (planeCoef H *ᵥ (H.ι *ᵥ u)) (.inr t) = 0 := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«LatDec».«coef_ι» := P2M_GlobalTheory_ThK_PlaneCo_LatDec_coef___54615dc814a5
