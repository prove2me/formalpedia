-- Prove2me | solution 1 for GlobalTheory.TaylorShift.coeff_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:16:41.347605+00:00
-- url     : https://prove2.me/submissions/0b2433e6-4880-4aa1-9ec6-a1de437f8883

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTaylorShiftFrobeniusTwoVariableCompatible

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
variable {K : Type} [Field K] [CharZero K]
namespace GlobalTheory.TaylorShift
theorem _root_.solution (f : K⟦X⟧) (i : ℕ) :
    coeff i (shift f) = ((i.factorial : K)⁻¹) • (⇑(PowerSeries.derivative K))^[i] f :=
  coeff_shiftFun f i
end GlobalTheory.TaylorShift
