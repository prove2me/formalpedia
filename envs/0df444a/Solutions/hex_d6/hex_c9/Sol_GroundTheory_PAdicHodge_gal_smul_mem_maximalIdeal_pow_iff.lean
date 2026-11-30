-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_mem_maximalIdeal_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:43:52.670662+00:00
-- url     : https://prove2.me/submissions/2422fb26-5fe9-4749-abae-8cd7ed26ff98

import Mathlib
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Theorems.hex_f2.hex_46.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_map_mem_maximalIdeal_pow
import Theorems.hex_46.hex_cd.Thm_GroundTheory_PAdicHodge_gal_smul_mem_maximalIdeal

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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt (normInteger ℂ_[p]) p))
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "J" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => WittVector.fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : 𝔹) (n : ℕ) :
    σ • x ∈ maximalIdeal 𝔹 ^ n ↔ x ∈ maximalIdeal 𝔹 ^ n := by
  have key : ∀ (τ : Gal(PadicAlgCl p/K)) (y : 𝔹), y ∈ maximalIdeal 𝔹 ^ n →
      τ • y ∈ maximalIdeal 𝔹 ^ n := fun τ y hy =>
    IsPerfectoidField.map_mem_maximalIdeal_pow (F := galBdRHom τ)
      (fun z hz => gal_smul_mem_maximalIdeal τ hz) hy
  refine ⟨fun h => ?_, key σ x⟩
  have := key σ⁻¹ _ h
  rwa [inv_smul_smul] at this
end GroundTheory.PAdicHodge
