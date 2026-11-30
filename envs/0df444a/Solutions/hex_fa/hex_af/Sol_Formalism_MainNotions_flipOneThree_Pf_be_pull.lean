-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.be_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:20:32.944687+00:00
-- url     : https://prove2.me/submissions/b36bf75e-2fe8-4732-b4e4-1c903d0f836b

import Definitions.hex_f0.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfFintype
import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
import Theorems.hex_5f.hex_c0.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_pK_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (lam mu : Fin n' → Fin (m + 1) → ℤ) (f : Vsp R.Kf lam →ₗ[R.Kf] Vsp R.Kf mu)
    (g : Module.Dual R.Kf (Vsp R.Kf mu)) (v : Vsp R.Kf lam) :
    be p 1 lam v (((p : R.Kf) ^ (Ar 1 mu - Ar 1 lam)) • (g ∘ₗ f)) = be p 1 mu (f v) g := by
  unfold be
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← zpow_add₀ R.pK_ne, sub_add_cancel]
end Formalism.MainNotions.flipOneThree.Pf
