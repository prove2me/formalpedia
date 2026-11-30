-- Prove2me | solution 1 for GlobalTheory.ClassFin.SiegelBound.Bdd.adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:59.00244+00:00
-- url     : https://prove2.me/submissions/f3752e38-57ee-4499-b7f3-f0aa56af6f81

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_f8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra
import Theorems.hex_c3.hex_67.Thm_GlobalTheory_ClassFin_SiegelBound_Bdd_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.SiegelBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Type}
namespace GlobalTheory.ClassFin.SiegelBound
namespace Bdd
theorem _root_.solution {F : T → Matrix ι ι ℂ} (hF : Bdd F) : Bdd fun t => (F t).adjugate :=
  hF.comp (f := fun y => y.adjugate) (continuous_id.matrix_adjugate)
end Bdd
end GlobalTheory.ClassFin.SiegelBound
