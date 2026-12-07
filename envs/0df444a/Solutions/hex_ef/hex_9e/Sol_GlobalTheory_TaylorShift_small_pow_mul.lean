-- Prove2me | solution 1 for GlobalTheory.TaylorShift.small_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:49.072214+00:00
-- url     : https://prove2.me/submissions/1cc7ffba-24ab-4654-bb3c-726c210922bd

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTaylorShiftFrobeniusTwoVariableCompatible
import Theorems.hex_81.hex_8c.Thm_GlobalTheory_TaylorShift_small_mul
import Theorems.hex_a0.hex_9b.Thm_GlobalTheory_TaylorShift_twoVariableSeriesVanishesBelowDegree_one_shiftVariable
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TaylorShift
variable {K : Type} [Field K]
namespace GlobalTheory.TaylorShift
theorem _root_.solution (N : ℕ) (z : K⟦X⟧⟦X⟧) : Small N ((C (X : K⟦X⟧) + X) ^ N * z) := by
  induction N with
  | zero => intro i n h; omega
  | succ N ih =>
    rw [pow_succ', mul_assoc, add_comm N 1]
    exact small_mul twoVariableSeriesVanishesBelowDegree_one_shiftVariable ih
end GlobalTheory.TaylorShift
