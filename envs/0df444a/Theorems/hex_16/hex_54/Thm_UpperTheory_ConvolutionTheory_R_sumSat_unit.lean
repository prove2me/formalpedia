-- Prove2me | Theorems.hex_16.hex_54.Thm_UpperTheory_ConvolutionTheory_R_sumSat_unit
-- name    : UpperTheory.ConvolutionTheory.R.sumSat_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:13:06.385344+00:00
-- url     : https://prove2.me/theorems/16544108-89b3-5684-b9f0-27e034c06dd0
-- title:
--   R: sum Sat unit
-- statement:
--   The R construction uses the sum Sat unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/SumSatUnit.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/NormCharacterPowers/SumSatUnit.lean#L15-L18

import Definitions.hex_98.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_OrderAsym
import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_bc.hex_e1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChangeLifts_SplitLift
import Definitions.hex_74.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_SumSatUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V.Published UpperTheory.CBC PositivityTheory.RgJS
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R

theorem UpperTheory.ConvolutionTheory.R.sumSat_unit {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} (P : CG E n) :
    sumSat (m := fun _ : Unit => n) (fun _ => P) = P.HasSat := by sorry
