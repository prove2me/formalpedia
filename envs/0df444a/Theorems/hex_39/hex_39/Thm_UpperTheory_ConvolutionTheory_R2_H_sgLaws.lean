-- Prove2me | Theorems.hex_39.hex_39.Thm_UpperTheory_ConvolutionTheory_R2_H_sgLaws
-- name    : UpperTheory.ConvolutionTheory.R2.H.sgLaws
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:41:20.456015+00:00
-- url     : https://prove2.me/theorems/3939ba52-25a3-5ac2-9fa3-9a22e226a41a
-- title:
--   H: sg Laws
-- statement:
--   The H construction uses the sg Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/SgLaws.lean#L149-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/SgLaws.lean#L149-L157

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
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
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.H.sgLaws :
    ∀ (K : Type) [Field K] [NumberField K] (v : P K), (∀ x y, sg v (x + y) = sg v x + sg v y) ∧ (∀ (a : A K) x, a * sg v x = sg v (cp v a * x)) ∧ (∀ x, cp v (sg v x) = x) ∧
      (∀ x, ((idl v x : (A K)ˣ) : A K) = 1 + sg v ((x : Kv v) - 1)) ∧
      (∀ (g : GL (Fin 2) (Kv v)) i j, (lc v g).val i j = (1 : Matrix (Fin 2) (Fin 2) (A K)) i j + sg v (g.val i j - (1 : Matrix (Fin 2) (Fin 2) (Kv v)) i j)) ∧
      (∀ ϖ, IsU ϖ → ab (idl v ϖ) = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)⁻¹) ∧ (∀ x : (Kv v)ˣ, Valued.v (x : Kv v) = 1 → ab (idl v x) = 1) ∧
      (∀ x, (sg v x).1 = 0 ∧ ∀ v' ≠ v, (sg v x).2 v' = 0) ∧ Continuous (lc v) ∧ Continuous (sg v) := by sorry
