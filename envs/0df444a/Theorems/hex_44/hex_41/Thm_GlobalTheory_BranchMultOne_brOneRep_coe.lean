-- Prove2me | Theorems.hex_44.hex_41.Thm_GlobalTheory_BranchMultOne_brOneRep_coe
-- name    : GlobalTheory.BranchMultOne.brOneRep_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:43:54.080932+00:00
-- url     : https://prove2.me/theorems/4441f63e-ae95-5b5d-831b-2d3028e3f8cd
-- title:
--   Branch Mult One: br One Rep coe
-- statement:
--   The Branch Mult One construction uses the br One Rep coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L232-L235

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_8e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSmulBrStdOfEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BranchMultOne
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {N n : ℕ}

theorem GlobalTheory.BranchMultOne.brOneRep_coe (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n) (hI : Formalism.L2.Col.Br.Interlace hN lam sg)
    (hS : Formalism.L2.Col.Br.SameShift lam sg) (f : nablaSq ℂ N lam) :
    (((brOneRep hN lam sg hI hS).toLinearMap f : nablaSq ℂ n sg) : MvPolynomial (Fin n × Fin n) ℂ) =
      GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance.brOne ℂ hN lam sg f := by sorry
