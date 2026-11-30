-- Prove2me | solution 1 for GlobalTheory.PowerSeriesAdicEval.exists_eval_and_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:45:53.280782+00:00
-- url     : https://prove2.me/submissions/43f7b013-33b6-4085-8cd6-0dac0b3b2f47

import Mathlib
import Definitions.hex_ac.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfIsHausdorff
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_PowerSeriesAdicEval_exists_algHom_apply_X
import Theorems.hex_29.hex_21.Thm_GlobalTheory_PowerSeriesAdicEval_algHom_ext_of_isHausdorff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerSeriesAdicEval
open PowerSeries
namespace GlobalTheory.PowerSeriesAdicEval
theorem _root_.solution :
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (y : A),
      IsAdicComplete (Ideal.span {y}) A →
        (∃ ev : PowerSeries R →ₐ[R] A, ev PowerSeries.X = y) ∧
          ∀ f f' : PowerSeries R →ₐ[R] A, f PowerSeries.X = f' PowerSeries.X →
            y ∣ f PowerSeries.X → f = f' := by
  intro R A _ _ _ y h
  exact ⟨exists_algHom_apply_X (Ideal.span {y}) (Ideal.mem_span_singleton_self y),
    fun f f' h1 h2 => algHom_ext_of_isHausdorff (Ideal.span {y}) f f' h1
      (Ideal.mem_span_singleton.2 h2)⟩
end GlobalTheory.PowerSeriesAdicEval
