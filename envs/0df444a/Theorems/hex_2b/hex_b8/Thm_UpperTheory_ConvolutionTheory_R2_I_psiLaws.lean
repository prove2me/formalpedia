-- Prove2me | Theorems.hex_2b.hex_b8.Thm_UpperTheory_ConvolutionTheory_R2_I_psiLaws
-- name    : UpperTheory.ConvolutionTheory.R2.I.psiLaws
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:47:02.098484+00:00
-- url     : https://prove2.me/theorems/2bb841d8-fee3-5476-ab39-bc89e7d245f9
-- title:
--   I: psi Laws
-- statement:
--   The I construction uses the psi Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/PsiLaws.lean#L85-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/PsiLaws.lean#L85-L98

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
import Definitions.hex_d8.hex_02.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_PsiLaws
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

theorem UpperTheory.ConvolutionTheory.R2.I.psiLaws :
    ∀ (F : Type) [Field F] [NumberField F] (v : P F), localAdelicChar F v ≠ 1 ∧ (∀ x, ψ (sg v x) = ψl v x) ∧ (∀ x y, ψl v (x + y) = ψl v x * ψl v y) ∧
      IsLocallyConstant (ψl v) ∧ (∀ x : Kv v, x ≠ 0 → ∃ s, ψl v (s * x) ≠ 1) ∧
      ∀ t : (Kv v)ˣ, ab (idl v t) = (GroundTheory.LocalField.modulus (t : Kv v) : ℝ) := by sorry
