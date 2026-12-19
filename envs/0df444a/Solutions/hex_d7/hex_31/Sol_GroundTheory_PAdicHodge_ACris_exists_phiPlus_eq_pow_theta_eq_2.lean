-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.exists_phiPlus_eq_pow_theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:42:23.169281+00:00
-- url     : https://prove2.me/submissions/aad04009-4112-415a-b674-6c0f85bd825a

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Theorems.hex_85.hex_34.Thm_GroundTheory_PAdicHodge_ACris_exists_phiPlus_eq_theta_eq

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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {m : ℕ} (hm : 1 ≤ m) (c : ℂ_[p]) :
    ∃ y : (BCrisPlus ℂ_[p] p), phiPlus ℂ_[p] p y = (p : (BCrisPlus ℂ_[p] p)) ^ m * y ∧ θdR (iotaPlus ℂ_[p] p y) = c := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨y1, h1, h1'⟩ := exists_phiPlus_eq_theta_eq c
  obtain ⟨y0, h0, h0'⟩ := exists_phiPlus_eq_theta_eq (p := p) 1
  refine ⟨y1 * y0 ^ k, ?_, ?_⟩
  · rw [map_mul, map_pow, h1, h0]
    ring
  · rw [map_mul, map_mul, map_pow, map_pow, h1', h0', one_pow, mul_one]
end GroundTheory.PAdicHodge.ACris
