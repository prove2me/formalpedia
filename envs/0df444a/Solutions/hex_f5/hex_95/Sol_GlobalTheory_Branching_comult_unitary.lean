-- Prove2me | solution 1 for GlobalTheory.Branching.comult_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:02.100365+00:00
-- url     : https://prove2.me/submissions/ff47f3e9-32d4-4d38-aeeb-6270f192de44

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
import Definitions.hex_99.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InitMinorNeZeroOfStrictMono
import Definitions.hex_87.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankLeFinrankDirectSumBelow
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Definitions.hex_b2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankIntertwiningMapDirectSum
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Theorems.hex_06.hex_ba.Thm_GlobalTheory_Branching_intertwining_unitary_eq_zero
import Theorems.hex_97.hex_e3.Thm_GlobalTheory_Branching_comult_of_irreducible
import Theorems.hex_c5.hex_5c.Thm_GlobalTheory_Branching_isIrreducible_smallRep_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
open GlobalTheory GlobalTheory.Branching
namespace GlobalTheory.Branching
theorem _root_.solution (n N : ℕ) (h : n + 1 = N) (lam : DomWeight N) (mu : DomWeight n) :
    (Interlace h lam mu → Module.finrank ℂ ((resRep (unitaryIncl n) h lam).IntertwiningMap
        (smallRep (unitaryIncl n) mu)) = 1) ∧
      (¬ Interlace h lam mu → Module.finrank ℂ ((resRep (unitaryIncl n) h lam).IntertwiningMap
        (smallRep (unitaryIncl n) mu)) = 0) :=
  comult_of_irreducible _ h lam (isIrreducible_smallRep_unitary n) (intertwining_unitary_eq_zero n) mu
end GlobalTheory.Branching
