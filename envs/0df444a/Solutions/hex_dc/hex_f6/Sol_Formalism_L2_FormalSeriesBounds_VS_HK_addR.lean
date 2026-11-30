-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.HK_addR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:26:29.32508+00:00
-- url     : https://prove2.me/submissions/2ebbb627-63e7-48b5-9a0b-3006036d22b8

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_da.hex_f5.Thm_Formalism_L2_FormalSeriesBounds_VS_EK_add
import Theorems.hex_37.hex_b6.Thm_Formalism_L2_FormalSeriesBounds_VS_gauge_congr_additive_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution {κ κ₁ κ₂ : WVO (IS I0) → C} (h : GK Y p κ) (h₁ : GK Y p κ₁) (h₂ : GK Y p κ₂) :
    Cg V (AA Y p) (HK Y p κ (κ₁ + κ₂)) (HK Y p κ κ₁ + HK Y p κ κ₂) := by
  have e := gauge_congr_additive_right (Y := Y) (cc_AA Y p) h h₁ h₂
  rw [EK_add] at e
  exact e
end Formalism.L2.FormalSeriesBounds.VS
