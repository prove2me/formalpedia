-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.mem_levelIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:07:49.520783+00:00
-- url     : https://prove2.me/submissions/fbe809c4-f912-4758-a346-ce69d458d947

import Mathlib
import Definitions.hex_10.hex_2f.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDoubleCoset
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Theorems.hex_2b.hex_03.Thm_GroundTheory_Automorphic_GL2Classical_coe_levelUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (N : ℕ) [NeZero N] (x : 𝔸f) :
    x ∈ levelIdeal N ↔ ((levelUnit N)⁻¹ : 𝔸fˣ) * x ∈ integralFiniteAdeles (𝓞 ℚ) ℚ := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [← coe_levelUnit N, ← mul_assoc, Units.inv_mul, one_mul]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [← coe_levelUnit N, ← mul_assoc, Units.mul_inv, one_mul]
end GroundTheory.Automorphic.GL2Classical
