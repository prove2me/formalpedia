-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.image_iotaPlus_fixedPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T23:54:49.930634+00:00
-- url     : https://prove2.me/submissions/81d7b6d1-0ee5-4986-b3e9-5519c063905f

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_6f.hex_24.Thm_GroundTheory_PAdicHodge_ACris_bCrisPlus_fixed
import Theorems.hex_31.hex_8b.Thm_GroundTheory_PAdicHodge_ACris_exists_bCrisPlus_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution :
    iotaPlus ℂ_[p] p '' MulAction.fixedPoints Gal(PadicAlgCl p/K) (BCrisPlus ℂ_[p] p) =
      algClToBdR p '' (maxUnramified p K : Set (PadicAlgCl p)) := by
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, hxk⟩ := bCrisPlus_fixed x hx
    exact ⟨k, hk, hxk.symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨x, hx, hxk⟩ := exists_bCrisPlus_fixed hk
    exact ⟨x, hx, hxk⟩
end GroundTheory.PAdicHodge.ACris
