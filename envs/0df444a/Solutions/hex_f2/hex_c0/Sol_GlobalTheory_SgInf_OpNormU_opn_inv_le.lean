-- Prove2me | solution 1 for GlobalTheory.SgInf.OpNormU.opn_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:13:04.718142+00:00
-- url     : https://prove2.me/submissions/e739d1e3-77e5-4713-add2-7ba0ef0f1588

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormProperties
import Theorems.hex_48.hex_bc.Thm_GlobalTheory_SgInf_OpNormU_opn_conjTranspose
import Theorems.hex_30.hex_94.Thm_GlobalTheory_SgInf_OpNormU_opn_Hpk
import Theorems.hex_ff.hex_70.Thm_GlobalTheory_SgInf_OpNormU_inv_eq
import Theorems.hex_f9.hex_66.Thm_GlobalTheory_SgInf_opn_mul_le
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.OpNormU
variable {k r : ℕ}
namespace GlobalTheory.SgInf.OpNormU
theorem _root_.solution {g : Mat k r} (hg : g ∈ GG k r) : opn g⁻¹ ≤ opn g := by
  rw [inv_eq hg]
  calc opn (Hpk k r * gᴴ * Hpk k r) ≤ opn (Hpk k r) * opn gᴴ * opn (Hpk k r) :=
        (opn_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opn_mul_le _ _) (opn_nonneg _))
    _ = opn g := by rw [opn_Hpk, opn_conjTranspose]; ring
end GlobalTheory.SgInf.OpNormU
