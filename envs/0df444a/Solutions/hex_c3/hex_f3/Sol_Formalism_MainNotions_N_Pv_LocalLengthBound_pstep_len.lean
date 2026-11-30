-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.pstep_len
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:01:07.588059+00:00
-- url     : https://prove2.me/submissions/6d28f17e-24df-48a6-9192-d48e977d55c0

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Theorems.hex_da.hex_6c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_kerSub_le
import Theorems.hex_79.hex_8e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_kerSub_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (A : Submodule O FF) {M : Type} [AddCommGroup M] [Module O M]
    (w : ↥A →ₗ[O] M) (Y : Submodule O M) {lenO : ℕ∞} {m : ℕ} {c : ℝ} (L kO : ℕ)
    (hL : Module.length O (M ⧸ Y) ≤ (L : ℕ∞)) (hk : lenO = kO) (hc : (L : ℝ) ≤ c * kO) :
    PStep lenO m c A (kerSub A w Y) False := by
  refine ⟨kerSub_le A w Y, M ⧸ Y, inferInstance, inferInstance, Y.mkQ.comp w, fun x => ?_,
    fun h => h.elim, fun _ => ⟨L, kO, hL, hk, hc⟩⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_kerSub_coe]
end Formalism.MainNotions.N.Pv.LocalLengthBound
