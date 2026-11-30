-- Prove2me | Theorems.hex_3b.hex_01.Thm_GlobalTheory_SignBasis_mem_of_fixed
-- name    : GlobalTheory.SignBasis.mem_of_fixed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:57:55.403698+00:00
-- url     : https://prove2.me/theorems/3b0178cf-4016-5484-9b02-5b59737eecb7
-- title:
--   Sign Basis: mem of fixed
-- statement:
--   The Sign Basis construction uses the mem of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SignInvolutionDiagonalIff.lean#L99-L105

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
omit [StarRing E]

theorem GlobalTheory.SignBasis.mem_of_fixed [CharZero E] {P N : Submodule E M} (hc : IsCompl P N) (s : Module.End E M)
    (hP : ∀ x ∈ P, s x = x) (hN : ∀ x ∈ N, s x = -x) (x : M) (hx : s x = x) : x ∈ P := by sorry
