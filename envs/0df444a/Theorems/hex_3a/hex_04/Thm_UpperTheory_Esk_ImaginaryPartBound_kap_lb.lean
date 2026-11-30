-- Prove2me | Theorems.hex_3a.hex_04.Thm_UpperTheory_Esk_ImaginaryPartBound_kap_lb
-- name    : UpperTheory.Esk.ImaginaryPartBound.kap_lb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:12:23.245482+00:00
-- url     : https://prove2.me/theorems/3a04e772-d7ed-58d2-b1f9-f0ccfdc9f30e
-- title:
--   Imaginary Part Bound: kap lb
-- statement:
--   The Imaginary Part Bound construction uses the kap lb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L78-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean#L78-L106

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk

theorem UpperTheory.Esk.ImaginaryPartBound.kap_lb (C c U : ℝ) (hc : 0 < c) (z w : P) (hz : |z.1.re| ≤ C ∧ c ≤ |z.1.im| ∧ |z.1.im| ≤ U)
    (hw : |w.1.re| ≤ C ∧ c ≤ |w.1.im| ∧ |w.1.im| ≤ U) (hzw : 0 < z.1.im * w.1.im) :
    c ^ 2 / (C ^ 2 + U ^ 2) ≤ kap z w := by sorry
