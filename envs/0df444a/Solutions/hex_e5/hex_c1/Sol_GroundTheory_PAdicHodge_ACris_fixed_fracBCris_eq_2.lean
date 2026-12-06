-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.fixed_fracBCris_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:07:57.264175+00:00
-- url     : https://prove2.me/submissions/227026f3-b4fd-4d1d-ab83-2738f5021ef9

import Mathlib
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Theorems.hex_b3.hex_83.Thm_GroundTheory_PAdicHodge_ACris_fracBCris_fixed
import Theorems.hex_ea.hex_ad.Thm_GroundTheory_PAdicHodge_ACris_mem_fracBCris_of_mem_maxUnramified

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
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [FiniteDimensional ℚ_[p] K] :
    {x : 𝔹dR | x ∈ fracBCris hε hζ ∧ ∀ σ : Gal(PadicAlgCl p/K), σ • x = x} =
      algClToBdRField p '' (maxUnramified p K : Set (PadicAlgCl p)) := by
  ext x
  constructor
  · rintro ⟨hx, hfix⟩
    obtain ⟨k, hk, rfl⟩ := fracBCris_fixed hε hζ hx hfix
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact mem_fracBCris_of_mem_maxUnramified hε hζ hk
end GroundTheory.PAdicHodge.ACris
