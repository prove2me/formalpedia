-- Prove2me | solution 2 for ReciprocityTheory.DiscreteGroups.LocalClassField.uval_rho
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:09.158923+00:00
-- url     : https://prove2.me/submissions/4d48934a-f170-4814-a9f4-71551953e6c4

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_96.hex_84.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandE
import Definitions.hex_8b.hex_c8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnitsHerbrandF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [(subG p K L).Normal]
theorem solution (σ : GK p K) (w : (layerU p K L).V) :
    uval ((layerU p K L).rho (QuotientGroup.mk σ) w) = σ (uval w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
