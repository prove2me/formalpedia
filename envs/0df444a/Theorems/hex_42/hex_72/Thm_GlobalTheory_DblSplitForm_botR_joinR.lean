-- Prove2me | Theorems.hex_42.hex_72.Thm_GlobalTheory_DblSplitForm_botR_joinR
-- name    : GlobalTheory.DblSplitForm.botR_joinR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:31:19.088908+00:00
-- url     : https://prove2.me/theorems/4272d5b9-8b36-5c63-8f20-e343c634248f
-- title:
--   Dbl Split Form: bot R join R
-- statement:
--   The Dbl Split Form construction uses the bot R join R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantFormDoubledSpaceSplitPlace.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantFormDoubledSpaceSplitPlace.lean#L97-L100

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_42.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaTApply
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceConjHeisenbergInvariantFormStatement
import Definitions.hex_2e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOpDoubledGramDoublingThetaTensor
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_30.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaFunOrientedModelCmStatement
import Definitions.hex_bc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantFormDoubledSpaceSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.DblSplitForm
open Formalism.IndefR.DatumF GlobalTheory.DblTargetDelta GlobalTheory.WeilSchrodinger.DblTargetF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {nS nT : ℕ}

theorem GlobalTheory.DblSplitForm.botR_joinR (x₁ x₂ : WOF F E nS nT) : botR (joinR x₁ x₂) = x₂ := by sorry
