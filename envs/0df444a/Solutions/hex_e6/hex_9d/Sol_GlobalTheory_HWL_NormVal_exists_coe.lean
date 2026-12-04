-- Prove2me | solution 1 for GlobalTheory.HWL.NormVal.exists_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:39.556245+00:00
-- url     : https://prove2.me/submissions/b5d48a76-3b80-49e8-b6cc-5c655b29f0ae

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.NormVal
variable {K : Type*} [Field K]
namespace GlobalTheory.HWL.NormVal
theorem _root_.solution (v : AddValuation K (WithTop ℚ)) {x : K} (hx : x ≠ 0) :
    ∃ r : ℚ, v x = (r : WithTop ℚ) := by
  have h : v x + v x⁻¹ = 0 := by rw [← v.map_mul, mul_inv_cancel₀ hx, v.map_one]
  have h' : v x ≠ ⊤ := by
    intro e
    rw [e, top_add] at h
    exact WithTop.top_ne_zero h
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h'
  exact ⟨r, hr.symm⟩
end GlobalTheory.HWL.NormVal
