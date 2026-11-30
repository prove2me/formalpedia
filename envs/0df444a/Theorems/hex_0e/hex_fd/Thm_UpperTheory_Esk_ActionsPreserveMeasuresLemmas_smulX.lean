-- Prove2me | Theorems.hex_0e.hex_fd.Thm_UpperTheory_Esk_ActionsPreserveMeasuresLemmas_smulX
-- name    : UpperTheory.Esk.ActionsPreserveMeasuresLemmas.smulX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:56.584997+00:00
-- url     : https://prove2.me/theorems/0efd7793-9d87-434e-8933-65f17277f6bd
-- title:
--   Actions Preserve Measures Lemmas: smul X
-- statement:
--   The Actions Preserve Measures Lemmas construction uses the smul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ActionsPreserveMeasuresProof.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ActionsPreserveMeasuresProof.lean#L27-L28

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_c1.hex_3e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ActionsPreserveMeasuresProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ActionsPreserveMeasuresLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.ActionsPreserveMeasuresLemmas.smulX {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf) (g : GL (Fin 2) F) (z : D.Xs) :
    ((g : PG F) • z) = (fun v => D.r v g • z v : I → P) := by sorry
