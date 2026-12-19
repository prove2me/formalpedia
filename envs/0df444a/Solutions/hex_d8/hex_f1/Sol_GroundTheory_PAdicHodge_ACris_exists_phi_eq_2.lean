-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.exists_phi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:42:23.16151+00:00
-- url     : https://prove2.me/submissions/63ef0139-492b-4b83-9307-2ccd8f1031cf

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Theorems.hex_32.hex_c8.Thm_GroundTheory_PAdicHodge_ACris_exists_phiAway_eq
import Theorems.hex_dc.hex_d0.Thm_GroundTheory_PAdicHodge_ACris_exists_eq_add_p_pow_mul
import Theorems.hex_ee.hex_73.Thm_GroundTheory_PAdicHodge_ACris_coe_phiZero
import Theorems.hex_ee.hex_75.Thm_GroundTheory_PAdicHodge_ACris_phi_of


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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (y : ACris K p) :
    ∃ w : AInf K p, ∃ z : ACris K p,
      phi K p y = algebraMap (AInf K p) (ACris K p) w + (p : ACris K p) * z := by
  obtain ⟨y₀, z₁, rfl⟩ := exists_eq_add_p_pow_mul 1 y
  obtain ⟨w, z, hz, e⟩ := exists_phiAway_eq y₀.2
  refine ⟨w, algebraMap (ACrisZero K p) (ACris K p) ⟨z, hz⟩ + phi K p z₁, ?_⟩
  have e' : phiZero K p y₀ = algebraMap (AInf K p) (ACrisZero K p) w +
      (p : ACrisZero K p) * ⟨z, hz⟩ :=
    Subtype.ext (by rw [coe_phiZero, e]; rfl)
  have hof : phi K p (algebraMap (ACrisZero K p) (ACris K p) y₀) =
      algebraMap (ACrisZero K p) (ACris K p) (phiZero K p y₀) := phi_of y₀
  have hw : algebraMap (AInf K p) (ACris K p) w =
      algebraMap (ACrisZero K p) (ACris K p) (algebraMap (AInf K p) (ACrisZero K p) w) :=
    AdicCompletion.algebraMap_apply _ w
  rw [map_add, map_mul, pow_one, map_natCast, hof, e', map_add, map_mul, map_natCast, hw, mul_add,
    add_assoc]
end GroundTheory.PAdicHodge.ACris
