-- Prove2me | solution 1 for PI.VolSemiDirect.W.ratV_pXv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:47:30.582433+00:00
-- url     : https://prove2.me/submissions/e96b69d7-1041-4b90-aed8-dd163d0f4793

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Theorems.hex_42.hex_04.Thm_PI_VolSemiDirect_W_PG_Dat_pXv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {σ J P T}
variable (R : Type) [CommRing R] [Algebra F R]
namespace PI.VolSemiDirect.W
theorem _root_.solution (v : Fin M → E) :
    (datR R σ J P T).pXv (ratV (F := F) R v) = ratV (F := F) R ((datE σ J P T).pXv v) := by
  rw [PG.Dat.pXv_apply, PG.Dat.pXv_apply]
  show ∑ a, hR R σ J (ratV (F := F) R (P.e a)) (ratV (F := F) R v) • ratV (F := F) R (P.f a) =
    ratV (F := F) R (∑ a, hE σ J (P.e a) v • P.f a)
  simp only [hR_ratV]
  funext i
  simp [ratV, Finset.sum_apply, map_sum]
end PI.VolSemiDirect.W
