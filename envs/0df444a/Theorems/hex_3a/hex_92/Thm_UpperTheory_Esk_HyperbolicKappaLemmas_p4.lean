-- Prove2me | Theorems.hex_3a.hex_92.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_p4
-- name    : UpperTheory.Esk.HyperbolicKappaLemmas.p4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:04:51.615375+00:00
-- url     : https://prove2.me/theorems/3a921f36-6374-49b9-817c-ba29847fdfd9
-- title:
--   Hyperbolic Kappa Lemmas: p4
-- statement:
--   The Hyperbolic Kappa Lemmas construction uses the p4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicKappaPropertiesProof.lean#L88-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicKappaPropertiesProof.lean#L88-L102

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_75.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicKappaPropertiesProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicKappaLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.HyperbolicKappaLemmas.p4 (z w : P) : kap z w * |w.1.im| ≤ 4 * |z.1.im| := by sorry
