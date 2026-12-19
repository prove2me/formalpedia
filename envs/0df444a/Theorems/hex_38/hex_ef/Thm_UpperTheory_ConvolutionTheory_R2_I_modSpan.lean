-- Prove2me | Theorems.hex_38.hex_ef.Thm_UpperTheory_ConvolutionTheory_R2_I_modSpan
-- name    : UpperTheory.ConvolutionTheory.R2.I.modSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:29:29.368481+00:00
-- url     : https://prove2.me/theorems/38efb8b4-6e1b-5b81-b05a-27d08c8efb8e
-- title:
--   I: mod Span
-- statement:
--   The I construction uses the mod Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/ModSpan.lean#L37-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/ModSpan.lean#L37-L61

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_81.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_TenSpan
import Definitions.hex_c0.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_InfOrthWW
import Definitions.hex_4f.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_ExPhi
import Definitions.hex_25.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_JmMeasurable
import Definitions.hex_e0.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_FockSt
import Definitions.hex_2e.hex_21.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_ModSpan
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_b9.hex_f8.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SB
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.ConvolutionTheory.R2.I
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.I.modSpan :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) (v : P F) (θ : Kv v), θ ^ 2 = algebraMap F (Kv v) D.δ → θ ≠ 0 →
      Fock D.δ ≤ Submodule.span ℂ {φ : S4 F | ∃ u a, Mod v θ W u ∧ a ∈ SB (M2 v) ∧ φ.1 = ten v θ u (Pt a)} := by sorry
