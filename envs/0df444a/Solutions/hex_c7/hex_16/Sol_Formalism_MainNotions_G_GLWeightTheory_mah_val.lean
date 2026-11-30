-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:26:11.402956+00:00
-- url     : https://prove2.me/submissions/409f7b45-669d-4cb9-89ff-15b5bdd9df78

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_2d.hex_40.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_newton
import Theorems.hex_8f.hex_66.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mono
import Theorems.hex_7f.hex_d2.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mul_nat
import Theorems.hex_dc.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} [Fact p.Prime] {θ s : ℝ} {f : ℕ → ℚ} (hθ : 0 ≤ θ) (h : Dec p θ s f) (n : ℕ) :
    PadicGe p (f n) s := by
  rw [mah_newton f n]
  refine padicGe_sum _ _ fun j _ => padicGe_mul_nat (padicGe_mono (h j) ?_) _
  have : 0 ≤ θ * (j : ℝ) := by positivity
  linarith
end Formalism.MainNotions.G.GLWeightTheory
