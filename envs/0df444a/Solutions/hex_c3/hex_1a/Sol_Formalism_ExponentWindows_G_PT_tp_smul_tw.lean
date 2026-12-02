-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.tp_smul_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:36:46.709142+00:00
-- url     : https://prove2.me/submissions/1f174cb6-32e7-40e1-8f98-3a13f3c197ee

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_a9.hex_d9.Thm_Formalism_ExponentWindows_G_PT_xi_mono
import Theorems.hex_24.hex_a2.Thm_Formalism_ExponentWindows_G_PT_tw_mono
import Theorems.hex_bc.hex_57.Thm_Formalism_ExponentWindows_G_xi_module_structure
import Theorems.hex_88.hex_7c.Thm_Formalism_ExponentWindows_G_xi_shift_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution (k : ℕ) (w : PowerSeries Ks) (m : ℤ) {f : Amb LL Ks D}
    (hf : f ∈ Xi Ks (Tw (LL := LL) (D := D) m)) :
    HahnSeries.ofPowerSeries ℤ Ks (PowerSeries.X ^ k * w) • f ∈
      Xi Ks (Tw (LL := LL) (D := D) (m + k)) := by
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, mul_smul]
  have h1 := xi_module_structure LL Ks D _ (tw_mono m) w f hf
  change tp Ks (k : ℤ) • _ ∈ _
  rw [xi_shift_holds LL Ks D]
  refine xi_mono (fun i => ?_) h1
  simp only [Tw]
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega
end Formalism.ExponentWindows.G.PT
