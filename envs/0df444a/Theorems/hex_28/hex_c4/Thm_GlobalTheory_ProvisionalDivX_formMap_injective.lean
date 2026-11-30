-- Prove2me | Theorems.hex_28.hex_c4.Thm_GlobalTheory_ProvisionalDivX_formMap_injective
-- name    : GlobalTheory.ProvisionalDivX.formMap_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:58.314533+00:00
-- url     : https://prove2.me/theorems/28c4b664-7c0e-522e-a155-209817c66275
-- title:
--   Provisional Div X: form Map injective
-- statement:
--   The Provisional Div X construction uses the form Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsProvisionalDivX.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsProvisionalDivX.lean#L33-L37

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PointGlobalSectionsNeBot
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalShimX
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_dd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFramesNormAtEqNorm
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
noncomputable section
open GlobalTheory GlobalTheory.ProvisionalDivX
variable {K : Type} [Field K] (e : K →+* ℂ) {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ}
  (c : Module.Basis (Fin n) ℂ W)

theorem GlobalTheory.ProvisionalDivX.formMap_injective : Function.Injective (formMap e c) := by sorry
