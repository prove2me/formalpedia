-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.unit_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:09.486757+00:00
-- url     : https://prove2.me/submissions/bbe82b98-7973-4876-ac93-945f51bbcedc

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_36.hex_05.Thm_Formalism_ExponentWindows_G_PT_ofPS_inv_mul
import Theorems.hex_bc.hex_57.Thm_Formalism_ExponentWindows_G_xi_module_structure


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
theorem _root_.solution {X : ℤ → Submodule LL D} (hX : Monotone X) {a : PowerSeries Ks} (ha : IsUnit a)
    {f : Amb LL Ks D} (h : HahnSeries.ofPowerSeries ℤ Ks a • f ∈ Xi Ks X) : f ∈ Xi Ks X := by
  obtain ⟨u, rfl⟩ := ha
  have h1 := xi_module_structure LL Ks D X hX ((u⁻¹ : (PowerSeries Ks)ˣ) : PowerSeries Ks) _ h
  rwa [← mul_smul, ofPS_inv_mul, one_smul] at h1
end Formalism.ExponentWindows.G.PT
