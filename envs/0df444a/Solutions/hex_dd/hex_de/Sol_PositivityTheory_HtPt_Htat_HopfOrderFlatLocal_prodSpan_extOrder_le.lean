-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.HopfOrderFlatLocal.prodSpan_extOrder_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:20:26.327643+00:00
-- url     : https://prove2.me/submissions/460a61cf-8ead-4b12-9fc0-d912508919d1

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4c.hex_d4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatDesc
import Definitions.hex_87.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfDesc
import Theorems.hex_ad.hex_6b.Thm_PositivityTheory_HtPt_Htat_HopfOrderFlatLocal_mul_mem_span_prodSpan_of_mem_span
import Theorems.hex_1d.hex_35.Thm_PositivityTheory_HtPt_Htat_ext_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.HopfOrderFlatLocal
namespace PositivityTheory.HtPt.Htat.HopfOrderFlatLocal
theorem _root_.solution {R : Type} [CommRing R] {T : Type} [CommGroup T] {R' : Type}
    [CommRing R'] (φ : R →+* R') (A : Subalgebra R (T → R)) :
    prodSpan (extOrder φ A) ≤
      Submodule.span R' {g : T × T → R' | ∃ n ∈ prodSpan A, g = fun i => φ (n i)} := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem_span_prodSpan_of_mem_span φ A ((PositivityTheory.HtPt.Htat.ext_span R T R' φ A a).1 ha) ((PositivityTheory.HtPt.Htat.ext_span R T R' φ A b).1 hb)
end PositivityTheory.HtPt.Htat.HopfOrderFlatLocal
