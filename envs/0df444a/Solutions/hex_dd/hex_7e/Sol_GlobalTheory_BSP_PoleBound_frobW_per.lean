-- Prove2me | solution 1 for GlobalTheory.BSP.PoleBound.frobW_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:42.330508+00:00
-- url     : https://prove2.me/submissions/7ca0bd15-ff9f-4ee5-be89-0aa1f8c7cdca

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_6b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeCoeffTensorAinfOfFrobeniusEqMatrixMul
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfLiftPeriodPowSmulIntertwiner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.PoleBound
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {τ : Ainf l}
namespace GlobalTheory.BSP.PoleBound
theorem _root_.solution (hτ : bk.IsPer τ) : frobW l (inclW l τ) = bk.evW bk.E * inclW l τ := by
  rw [frobW_inclW, hτ.1, map_mul]; rfl
end GlobalTheory.BSP.PoleBound
