-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.tenV_le_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:29:28.052683+00:00
-- url     : https://prove2.me/submissions/6fe86311-fb04-4584-a5cb-2fb32f7b8749

import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Theorems.hex_46.hex_95.Thm_Formalism_MainNotions_G_Inhab_mem_span_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ} (G : GAtP p) (h0 : ∀ v, G.P.lam0 v = fun _ _ => 0)
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (M : ∀ v, Submodule G.O (MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf))
    (h : ∀ v, M v ≤ Submodule.span G.O {1}) : G.P.tenV M ≤ Submodule.span G.O {1} := by
  unfold Places.tenV
  rw [Submodule.span_le]
  rintro _ ⟨F, hF, rfl⟩
  choose a ha using fun v => (mem_span_one G.O G.Kf _).1 (h v (hF v))
  refine (mem_span_one G.O G.Kf _).2 ⟨∏ v, a v, ?_⟩
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [ha v, Places.vEmb, rename_C]
end Formalism.MainNotions.G.Inhab
