-- Prove2me | Theorems.hex_06.hex_f4.Thm_GlobalTheory_SignBasis_re_form_eq_sum
-- name    : GlobalTheory.SignBasis.re_form_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:57:57.207714+00:00
-- url     : https://prove2.me/theorems/06f49297-7c53-55dd-9a57-dd57108f4d3f
-- title:
--   Sign Basis: re form eq sum
-- statement:
--   The Sign Basis construction uses the re form eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L26-L31

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_f1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SignBasis
variable {E M ι : Type} [Field E] [StarRing E] [AddCommGroup M] [Module E M] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.SignBasis.re_form_eq_sum (h : M →ₗ⋆[E] M →ₗ[E] E) (b : Module.Basis ι E M) (hb : ∀ i j, i ≠ j → h (b i) (b j) = 0)
    (t : E →+* ℂ) (ht : ∀ a, t (star a) = starRingEnd ℂ (t a)) (x : M) :
    (t (h x x)).re = ∑ i, Complex.normSq (t (b.repr x i)) * (t (h (b i) (b i))).re := by sorry
