-- Prove2me | Theorems.hex_1a.hex_d0.Thm_P2M_GlobalTheory_ThK_PlaneCo_Rat_bA__repr_inclR_34bf8d976769
-- name    : P2M_GlobalTheory_ThK_PlaneCo_Rat_bA__repr_inclR_34bf8d976769
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:37.725556+00:00
-- url     : https://prove2.me/theorems/1ad0ee96-304a-5e63-80f2-9cb0387ac9c3
-- title:
--   P2 M Global Theory Th K Plane Co Rat b A  repr incl R 34bf8d976769: P2 M Global Theory Th K Plane Co Rat b A  repr incl R 34bf8d976769
-- statement:
--   The P2 M Global Theory Th K Plane Co Rat b A  repr incl R 34bf8d976769 construction uses the P2 M Global Theory Th K Plane Co Rat b A  repr incl R 34bf8d976769 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRationalPoints.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRationalPoints.lean#L17-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_45.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.Rat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_PlaneCo_Rat_bA__repr_inclR_34bf8d976769 (e : E) (i : Fin (Module.finrank F E)) :
    (bA' F E).repr (inclR (F := F) (AF F) e) i = algebraMap F (AF F) ((bE' F E).repr e i) := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«Rat».«bA'_repr_inclR» := P2M_GlobalTheory_ThK_PlaneCo_Rat_bA__repr_inclR_34bf8d976769
