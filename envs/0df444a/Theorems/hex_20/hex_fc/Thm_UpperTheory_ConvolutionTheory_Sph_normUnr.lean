-- Prove2me | Theorems.hex_20.hex_fc.Thm_UpperTheory_ConvolutionTheory_Sph_normUnr
-- name    : UpperTheory.ConvolutionTheory.Sph.normUnr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T02:46:48.934488+00:00
-- url     : https://prove2.me/theorems/20fce27c-a57c-555f-91c8-f233bc34314b
-- title:
--   Sph: norm Unr
-- statement:
--   The Sph construction uses the norm Unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/NormUnr.lean#L50-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalIdeles/NormUnr.lean#L50-L71

import Mathlib
import Definitions.hex_7e.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_SphConj
import Definitions.hex_5e.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplitAlt
import Definitions.hex_f6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedAtValueHeckeCharCompIdeleNorm
import Definitions.hex_59.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeilGroupRestrictExtension
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_a8.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalIdeles_NormUnr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped GroundTheory.Global.AdeleBaseChange GroundTheory.Global.SemiLocal
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V.Published UpperTheory.CBC UpperTheory.ConvolutionTheory.T
open UpperTheory.ConvolutionTheory.Sph.NormUnramified

theorem UpperTheory.ConvolutionTheory.Sph.normUnr :
    UpperTheory.ConvolutionTheory.Sph.NormUnr := by sorry
