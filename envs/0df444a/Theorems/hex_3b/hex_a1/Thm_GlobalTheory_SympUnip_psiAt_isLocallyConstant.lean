-- Prove2me | Theorems.hex_3b.hex_a1.Thm_GlobalTheory_SympUnip_psiAt_isLocallyConstant
-- name    : GlobalTheory.SympUnip.psiAt_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:48:21.638349+00:00
-- url     : https://prove2.me/theorems/3ba1235c-33e3-5894-9d1f-ea69e6b315e9
-- title:
--   Symp Unip: psi At is Locally Constant
-- statement:
--   The Symp Unip construction uses the psi At is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForUnipotentMatrix.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForUnipotentMatrix.lean#L126-L128

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_19.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentRealisedOnAdelicSchwartz
import Definitions.hex_7b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForUnipotentMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympUnip
open GlobalTheory.SympChange GlobalTheory.AdelicSvNQuad GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SympUnip.psiAt_isLocallyConstant (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) (v : Pl F) :
    IsLocallyConstant (GlobalTheory.LatVac.psiAt ψ v) := by sorry
