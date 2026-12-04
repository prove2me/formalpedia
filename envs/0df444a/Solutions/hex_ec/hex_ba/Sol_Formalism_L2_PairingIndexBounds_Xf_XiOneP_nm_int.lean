-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.nm_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:05:11.934419+00:00
-- url     : https://prove2.me/submissions/bef166ba-ceb1-466b-a595-94ffac2e85c5

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_e2.hex_08.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_bet_sq
import Theorems.hex_68.hex_37.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_K_coords
import Theorems.hex_c2.hex_4f.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_coords
import Theorems.hex_77.hex_81.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_isInt_oE
import Theorems.hex_9e.hex_9e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_isInt_conj_oE
import Theorems.hex_56.hex_91.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_int_of_rat
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (z : 𝓞 D.host.K) : ∃ n : ℤ, oE D z * D.host.conj (oE D z) = n := by
  obtain ⟨a, b, hab⟩ := K_coords D (z : D.host.K).2
  change oE D z = _ at hab
  have hs : oE D z * D.host.conj (oE D z) = ((a ^ 2 + D.host.d * b ^ 2 : ℚ) : D.host.E) := by
    rw [hab, conj_coords]; push_cast; linear_combination (-(b : D.host.E) ^ 2) * bet_sq D
  have hi : IsIntegral ℤ ((a ^ 2 + D.host.d * b ^ 2 : ℚ) : D.host.E) :=
    hs ▸ (isInt_oE D z).mul (isInt_conj_oE D z)
  obtain ⟨k, hk⟩ := int_of_rat D hi
  exact ⟨k, by rw [hs, hk]; push_cast; rfl⟩
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
