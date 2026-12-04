-- Prove2me | solution 1 for GlobalTheory.BSP.HeightSInt.mem_of_l_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:56:23.842713+00:00
-- url     : https://prove2.me/submissions/c22902df-5348-426e-9c1e-adf5a0db764b

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluation
import Theorems.hex_48.hex_d2.Thm_GlobalTheory_BSP_HeightSInt_l_mul_cancel
import Theorems.hex_b6.hex_b2.Thm_GlobalTheory_BSP_HeightSInt_dvd_of_reduction_eq_zero
import Theorems.hex_4c.hex_04.Thm_GlobalTheory_BSP_HeightSInt_cc_evW
import Theorems.hex_8d.hex_dc.Thm_GlobalTheory_BSP_HeightSInt_cc_l_mul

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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.HeightSInt
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
namespace GlobalTheory.BSP.HeightSInt
theorem _root_.solution {v : WCb l} (h : (l : WCb l) * v ∈ bk.OE) : v ∈ bk.OE := by
  intro n
  obtain ⟨m, s, y, hs⟩ := h (n + 1)
  have h0 : e0 bk s = 0 := by
    have := congrArg WittVector.constantCoeff hs
    rw [map_add, pow_succ', mul_assoc, cc_l_mul, add_zero, cc_evW, mul_left_comm, cc_l_mul] at this
    exact (IsFractionRing.injective (OCb l) (Cb l)) (by rw [← this, map_zero])
  obtain ⟨s', rfl⟩ := dvd_of_reduction_eq_zero bk h0
  refine ⟨m, s', y, l_mul_cancel ?_⟩
  rw [map_mul, map_natCast] at hs
  rw [mul_add, mul_left_comm, hs]; ring
end GlobalTheory.BSP.HeightSInt
