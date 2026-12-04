-- Prove2me | solution 1 for GlobalTheory.SchurEquiv.Xof_mul_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:17.542587+00:00
-- url     : https://prove2.me/submissions/7149adb6-fb6d-40ed-8e49-d2f7ed081ad9

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurFunctionWhittakerEquivariant
import Theorems.hex_15.hex_99.Thm_GlobalTheory_SchurEquiv_Aof_isUT
import Theorems.hex_d6.hex_b7.Thm_GlobalTheory_SchurEquiv_Dof_isUT
import Theorems.hex_66.hex_fb.Thm_GlobalTheory_SchurEquiv_Xof_mul
import Theorems.hex_50.hex_1e.Thm_GlobalTheory_SchurEquiv_inv_first_column_of_upper_triangular
import Theorems.hex_d0.hex_a3.Thm_GlobalTheory_SchurEquiv_mul_first_column_of_unit_column
import Theorems.hex_36.hex_85.Thm_GlobalTheory_SchurEquiv_lastRow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SchurEquiv
open Matrix
variable {R : Type} [CommRing R]
variable {m r : ℕ}
variable {U : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R}
variable (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R)
namespace GlobalTheory.SchurEquiv
theorem _root_.solution (hU : IsUT U) (hD : IsUnit (Dof M).det) :
    Xof (U * M) (Fin.last m) 0 = Xof M (Fin.last m) 0 + Bof U (Fin.last m) 0 := by
  rw [Xof_mul M hU hD, Matrix.add_apply, mul_first_column_of_unit_column _ (inv_first_column_of_upper_triangular (Dof_isUT hU)), mul_first_column_of_unit_column _ (inv_first_column_of_upper_triangular (Dof_isUT hU)),
    lastRow_mul (Aof_isUT hU)]
end GlobalTheory.SchurEquiv
