-- Prove2me | Theorems.hex_38.hex_19.Thm_GlobalTheory_DimProdLab_lab_injective
-- name    : GlobalTheory.DimProdLab.lab_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:35:26.337607+00:00
-- url     : https://prove2.me/theorems/3819f5a1-6671-5a17-9076-fc316a74ac7d
-- title:
--   Dim Prod Lab: lab injective
-- statement:
--   The Dim Prod Lab construction uses the lab injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdLowestKTypeDimsIndepComplexEmbedding.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdLowestKTypeDimsIndepComplexEmbedding.lean#L15-L24

import Mathlib
import Definitions.hex_5d.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OneMeasureSizes
import Definitions.hex_98.hex_63.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ParabolicAtStandardWeylElement
import Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ConjModelCast
import Definitions.hex_e0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdLowestKTypeDimsIndepComplexEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DimProdLab

theorem GlobalTheory.DimProdLab.lab_injective {D : D7} (σ : D.what₂.LL →+* ℂ) : Function.Injective (lab σ : D.what₂.Tau → D.what₂.Tau) := by sorry
