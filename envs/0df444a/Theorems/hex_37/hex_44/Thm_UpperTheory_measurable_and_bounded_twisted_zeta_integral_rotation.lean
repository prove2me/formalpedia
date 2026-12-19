-- Prove2me | Theorems.hex_37.hex_44.Thm_UpperTheory_measurable_and_bounded_twisted_zeta_integral_rotation
-- name    : UpperTheory.measurable_and_bounded_twisted_zeta_integral_rotation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:44:39.328495+00:00
-- url     : https://prove2.me/theorems/3744f6c4-dda7-56b3-8fbe-884a99723ebe
-- title:
--   Upper Theory: measurable and bounded twisted zeta integral rotation
-- statement:
--   The Upper Theory construction uses the measurable and bounded twisted zeta integral rotation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MeasurableAndBoundedTwistedZetaIntegralRotation.lean#L216-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MeasurableAndBoundedTwistedZetaIntegralRotation.lean#L216-L257

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_c2.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NzCont
import Definitions.hex_ef.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_XgDefs
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_RatIdeleAbsRealIdeleNatIdeleUnitIdeles
import Definitions.hex_ad.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerFunctionContinuousBoundedEquivariant
import Definitions.hex_64.hex_b9.Def_Development_AutomorphicArithmetic_WhittakerHecke_HasSumCoprimeIntegralEqIdeleIntegral
import Definitions.hex_8e.hex_4e.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerUnipotentTranslateOfInfiniteComponentZe
import Definitions.hex_4a.hex_94.Def_Development_AutomorphicArithmetic_WhittakerHecke_RightInvariantBaseChangeUnipotentOfPlacesAboveFi
import Definitions.hex_42.hex_b6.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsFactorizationOfIdeleCongruenceDivisorLevel
import Definitions.hex_f6.hex_2e.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurableAndBoundedTwistedZetaIntegralRotation
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_82.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_rot
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.measurable_and_bounded_twisted_zeta_integral_rotation :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (D : Dat ℚ E) (P : CuspSub E 2) (ω χ : HChar ℚ),
        CenN P ω → Unit1 ω → (∀ a, (χ.1 a * ω.1 a) ^ 2 = 1) → ∀ (L N : ℕ), ChOk χ L → ∀ φ, admitted D ω φ → Gd D P L N φ → ∀ s : ℂ, 4 < s.re → Measurable (fun t : ℝ => Yt D χ φ s (rot t)) ∧ ∃ C : ℝ, ∀ t : ℝ, ‖Yt D χ φ s (rot t)‖ ≤ C := by sorry
