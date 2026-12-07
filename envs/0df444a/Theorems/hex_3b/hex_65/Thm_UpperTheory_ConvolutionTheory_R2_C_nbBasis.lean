-- Prove2me | Theorems.hex_3b.hex_65.Thm_UpperTheory_ConvolutionTheory_R2_C_nbBasis
-- name    : UpperTheory.ConvolutionTheory.R2.C.nbBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:34:26.983582+00:00
-- url     : https://prove2.me/theorems/3b65e04c-5563-583b-9d62-5a406919d950
-- title:
--   C: nb Basis
-- statement:
--   The C construction uses the nb Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/NbBasis.lean#L32-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianForms/NbBasis.lean#L32-L72

import Definitions.hex_53.hex_52.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NApply
import Definitions.hex_07.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_ImportsAlt
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_ca.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianForms_NbBasis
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
open UpperTheory.ConvolutionTheory.R2
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.C

theorem UpperTheory.ConvolutionTheory.R2.C.nbBasis :
    ∀ (F : Type) [Field F] [NumberField F], (∀ U ∈ 𝓝 (0 : A F), ∃ m : F, m ≠ 0 ∧ Dv 1 (rt m) ∧ ∀ x : A F, x.1 = 0 → Dv m x → x ∈ U) ∧
    ∀ m : F, m ≠ 0 → ∀ᶠ x in 𝓝 (0 : A F), Dv m x := by sorry
