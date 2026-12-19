-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.not_forall_galB_sub_eq_neg_kummerC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:23:57.297642+00:00
-- url     : https://prove2.me/submissions/fe75794b-986c-45ec-ab53-5f5631b5a8f7

import Mathlib
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Definitions.hex_ee.hex_6b.Def_GroundTheory_PAdicHodge_WAKummer
import Theorems.hex_85.hex_8f.Thm_GroundTheory_PAdicHodge_ACris_not_forall_galB_sub_eq_kummerC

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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    (u : BCris hε) :
    ¬ ∀ σ : Gal(PadicAlgCl p/K), galB hε σ u - u =
      -(algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε) := by
  intro hu
  refine not_forall_galB_sub_eq_kummerC (K := K) hε hζ (-u) fun σ => ?_
  have e := map_neg (galB hε σ) u
  linear_combination e - hu σ
end GroundTheory.PAdicHodge.ACris
