-- Prove2me | Theorems.hex_17.hex_7b.Thm_P2M_GlobalTheory_ThK_PlaneCo_hTens_add_left__92316f9f3e2d
-- name    : P2M_GlobalTheory_ThK_PlaneCo_hTens_add_left__92316f9f3e2d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:32:38.724058+00:00
-- url     : https://prove2.me/theorems/177b5769-d8ec-5b6b-b875-af46edd627f5
-- title:
--   P2 M Global Theory Th K Plane Co h Tens add left  92316f9f3e2d: P2 M Global Theory Th K Plane Co h Tens add left  92316f9f3e2d
-- statement:
--   The P2 M Global Theory Th K Plane Co h Tens add left  92316f9f3e2d construction uses the P2 M Global Theory Th K Plane Co h Tens add left  92316f9f3e2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOneLatticePlaneTransform.lean#L30-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_92.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformSymplectic
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOneLatticePlaneTransform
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
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β : Type} [Fintype α] [Fintype β]

theorem P2M_GlobalTheory_ThK_PlaneCo_hTens_add_left__92316f9f3e2d (JA : Matrix α α S) (JB : Matrix β β S) (x x' y : Matrix α β S) :
    hTens c JA JB (x + x') y = hTens c JA JB x y + hTens c JA JB x' y := by sorry

alias «GlobalTheory».«ThK».«PlaneCo».«hTens_add_left'» := P2M_GlobalTheory_ThK_PlaneCo_hTens_add_left__92316f9f3e2d
