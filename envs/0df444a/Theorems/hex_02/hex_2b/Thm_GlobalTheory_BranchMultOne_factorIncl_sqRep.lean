-- Prove2me | Theorems.hex_02.hex_2b.Thm_GlobalTheory_BranchMultOne_factorIncl_sqRep
-- name    : GlobalTheory.BranchMultOne.factorIncl_sqRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:45:25.591489+00:00
-- url     : https://prove2.me/theorems/022b73e3-e2b4-52fd-a32a-7ae9159a20f8
-- title:
--   Branch Mult One: factor Incl sq Rep
-- statement:
--   The Branch Mult One construction uses the factor Incl sq Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L159-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqSmulBrStdOfEquivariant.lean#L159-L168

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

theorem GlobalTheory.BranchMultOne.factorIncl_sqRep {n : ℕ} (lam : ι → DomWeight n) (τ₀ : ι) (i : VVIdx lam) (G : GL (Fin n) ℂ) (x : nablaSq ℂ n (lam τ₀)) :
    factorIncl lam τ₀ i (GlobalTheory.Branching.sqRep ℂ n (lam τ₀) G x) = rhoK lam (Function.update 1 τ₀ G) (factorIncl lam τ₀ i x) := by sorry
