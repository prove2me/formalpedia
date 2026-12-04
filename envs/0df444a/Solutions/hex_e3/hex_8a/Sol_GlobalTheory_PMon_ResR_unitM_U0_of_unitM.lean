-- Prove2me | solution 1 for GlobalTheory.PMon.ResR.unitM_U0_of_unitM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:17:56.564627+00:00
-- url     : https://prove2.me/submissions/da8c0415-2246-45d1-a0f3-f9a7db7ea2a9

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_bf.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBdRPlusUnitMatrixRestrictionLatticeMatrix
import Theorems.hex_08.hex_54.Thm_GlobalTheory_PMon_ResR_fil_mul_entries
import Theorems.hex_32.hex_2c.Thm_GlobalTheory_PMon_ResR_fil_blockDiagonal_entries
import Theorems.hex_16.hex_d5.Thm_GlobalTheory_PMon_ResR_fil_kd_entries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResR
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
namespace GlobalTheory.PMon.ResR
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (r : ℕ) (ω : Fin r → ↥(MaximalUnramifiedExtension l))
    (hdet : (frobMat ω).det ≠ 0) (n : Type) [Fintype n] [DecidableEq n] (U : Fin r → GL n P.R.BdR),
    (∀ m, UnitM P (U m)) → UnitM P (U0 P ω hdet U) := by
  intro l _ P r ω hdet n _ _ U hU
  constructor
  · unfold U0
    rw [Units.val_mul, ← map_inv]
    exact fil_mul_entries (fil_kd_entries _)
      (fil_blockDiagonal_entries _ fun m i j => (hU m).1 i j)
  · unfold U0
    rw [mul_inv_rev, inv_inv, Units.val_mul]
    exact fil_mul_entries
      (fil_blockDiagonal_entries _ fun m i j => (hU m).2 i j) (fil_kd_entries _)
end GlobalTheory.PMon.ResR
