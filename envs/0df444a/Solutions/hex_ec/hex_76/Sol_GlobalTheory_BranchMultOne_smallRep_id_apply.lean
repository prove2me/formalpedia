-- Prove2me | solution 1 for GlobalTheory.BranchMultOne.smallRep_id_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:17:51.028934+00:00
-- url     : https://prove2.me/submissions/a2abee62-8a70-444a-b51d-05c5d95322c6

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
namespace GlobalTheory.BranchMultOne
theorem _root_.solution {n : ℕ} (sg : DomWeight n) (g : GL (Fin n) ℂ) (x : nablaSq ℂ n sg) :
    GlobalTheory.Branching.smallRep (MonoidHom.id (GL (Fin n) ℂ)) sg g x = GlobalTheory.Branching.sqRep ℂ n sg g x := rfl
end GlobalTheory.BranchMultOne
