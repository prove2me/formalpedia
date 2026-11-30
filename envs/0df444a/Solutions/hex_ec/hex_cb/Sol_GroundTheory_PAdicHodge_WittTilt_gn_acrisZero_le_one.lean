-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.gn_acrisZero_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:37:51.56013+00:00
-- url     : https://prove2.me/submissions/f788da21-9560-486e-8cec-bc949ffb7156

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_07.hex_fe.Def_GroundTheory_PAdicHodge_BCrisNewtonNorm
import Theorems.hex_ad.hex_24.Thm_GroundTheory_PAdicHodge_WittTilt_gn_nonneg
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul
import Theorems.hex_1f.hex_6f.Thm_GroundTheory_PAdicHodge_WittTilt_gn_add_le
import Theorems.hex_65.hex_d5.Thm_GroundTheory_PAdicHodge_WittTilt_gn_algebraMap_le_one
import Theorems.hex_e0.hex_bd.Thm_GroundTheory_PAdicHodge_WittTilt_gn_dpow_le
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add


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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector Laurent
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "θ" => fontaineTheta (normInteger K) p
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution (hp0 : ‖(p : K)‖ ≤ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : 𝔸}
    (hz : z ∈ ACris.ACrisZero K p) : gn K p ρ z ≤ 1 := by
  have hz' : z ∈ Algebra.adjoin (AInf K p) {y | ∃ n : ℕ, ∃ x ∈ RingHom.ker θ, ACris.dpow n x = y} := hz
  clear hz
  induction hz' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, y, hy, rfl⟩ := hx
    exact gn_dpow_le hp0 hρ0 hρ1 hy n
  | algebraMap r => exact gn_algebraMap_le_one hρ0 hρ1.le r
  | add x y _ _ hx hy => exact (gn_add_le hρ0 hρ1 x y).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [gn_mul hρ0 hρ1]
    exact mul_le_one₀ hx (gn_nonneg hρ0 _) hy
end GroundTheory.PAdicHodge.WittTilt
