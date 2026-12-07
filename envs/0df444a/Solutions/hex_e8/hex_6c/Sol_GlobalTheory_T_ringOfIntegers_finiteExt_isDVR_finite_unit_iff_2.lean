-- Prove2me | solution 2 for GlobalTheory.T.ringOfIntegers_finiteExt_isDVR_finite_unit_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T21:15:42.608552+00:00
-- url     : https://prove2.me/submissions/8334b036-b07b-4968-acec-1a64fbc322d5

import Mathlib
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingOfIntegersFiniteExtIsDVRFiniteUnitIff
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingOfIntegersFiniteExtIsDVRFiniteUnitIffStatement
import Theorems.hex_97.hex_09.Thm_GlobalTheory_IntDvr_main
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
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l), IsDiscreteValuationRing ↥(OL K) ∧ Module.Finite ℤ_[l] ↥(OL K) ∧ ∀ x : ↥(OL K), IsUnit x ↔ IsUnit (intToOC K x) := by
  first
  | exact GlobalTheory.IntDvr.main
  | (intros; exact GlobalTheory.IntDvr.main)
  | (apply GlobalTheory.IntDvr.main <;> first | assumption | infer_instance)
