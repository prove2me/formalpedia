-- Prove2me | solution 1 for GlobalTheory.BSP.wq_map_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:30:24.770579+00:00
-- url     : https://prove2.me/submissions/0c63532a-fc6e-4e18-b9d7-bd4d95ccf4e6

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingOfIntegersFiniteExtIsDVRFiniteUnitIffStatement
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittResidueFieldInRingOfIntegersStatement
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserEisensteinNotInXPowStatement
import Definitions.hex_d8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinQuotientEisensteinEquivStatement
import Definitions.hex_14.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinDistinguishedPowerSeriesAdicCompleteStatement
import Definitions.hex_40.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinEvalTeichmullerTiltStatement
import Definitions.hex_97.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanEqKerThetaOfDistinguishedAinfStatement
import Definitions.hex_f5.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyBreuilKisinDatum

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
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
theorem _root_.solution {l : ℕ} [Fact l.Prime] {a : ℕ} [NeZero a] {O : Type} [CommRing O] [IsDomain O]
    [CharZero O] (w : Wq l a →+* O) : Function.Injective w := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h0
  obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
  rw [map_mul, map_pow, map_natCast] at hx
  rcases mul_eq_zero.1 hx with h | h
  · exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h
  · exact (u.isUnit.map w).ne_zero h
end GlobalTheory.BSP
