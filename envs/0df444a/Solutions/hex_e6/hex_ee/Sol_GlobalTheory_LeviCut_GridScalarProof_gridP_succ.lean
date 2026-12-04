-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.gridP_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:34:10.610961+00:00
-- url     : https://prove2.me/submissions/53b01eac-e8af-445a-81a4-749f795bab14

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℚ M] (D : ℕ → ℕ → Module.End ℚ M) (K a b t : ℕ) :
    gridP D K a b (t + 1) = rowP D K t a b * gridP D K a b t := by
  simp only [gridP, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons, List.prod_cons]
end GlobalTheory.LeviCut.GridScalarProof
