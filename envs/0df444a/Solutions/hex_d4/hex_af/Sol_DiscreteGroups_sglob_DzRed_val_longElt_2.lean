-- Prove2me | solution 2 for DiscreteGroups.sglob.DzRed.val_longElt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:12.932144+00:00
-- url     : https://prove2.me/submissions/58199b7a-d98b-498d-aeae-d5da82c12dd6

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {R : Type} [CommRing R]
theorem solution (n : ℕ) (i j : Fin n) :
    (longElt n R : Matrix (Fin n) (Fin n) R) i j = if j = i.rev then 1 else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
