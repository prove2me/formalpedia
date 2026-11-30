-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.flow_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:39:04.75553+00:00
-- url     : https://prove2.me/submissions/db222c27-dca6-4fcf-b16f-e43aa8af893a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_25.hex_24.Thm_GlobalTheory_MomOne_UW_equation
import Theorems.hex_2b.hex_0a.Thm_GlobalTheory_MomOne_UW_hasDerivAt_x_of_not_mem_lattice
import Theorems.hex_37.hex_e7.Thm_GlobalTheory_MomOne_UW_hasDerivAt_y
import Theorems.hex_9f.hex_2d.Thm_GlobalTheory_MomOne_UW_u_ev
import Theorems.hex_c3.hex_ac.Thm_GlobalTheory_MomOne_UW_w_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution (h : M.Ok) {z : ℂ} (hz : z ∉ M.L.lattice) (hy : M.y z ≠ 0) :
    M.w z = M.u z ^ 3 + M.ι.symm M.W.a₁ * M.u z * M.w z + M.ι.symm M.W.a₂ * M.u z ^ 2 * M.w z +
      M.ι.symm M.W.a₃ * M.w z ^ 2 + M.ι.symm M.W.a₄ * M.u z * M.w z ^ 2 +
      M.ι.symm M.W.a₆ * M.w z ^ 3 ∧
    deriv M.u z = M.c * (1 - M.ι.symm M.W.a₁ * M.u z - M.ι.symm M.W.a₂ * M.u z ^ 2 -
      2 * M.ι.symm M.W.a₃ * M.w z - 2 * M.ι.symm M.W.a₄ * M.u z * M.w z -
      3 * M.ι.symm M.W.a₆ * M.w z ^ 2) ∧
    deriv M.w z = M.c * (3 * M.u z ^ 2 + M.ι.symm M.W.a₁ * M.w z +
      2 * M.ι.symm M.W.a₂ * M.u z * M.w z + M.ι.symm M.W.a₄ * M.w z ^ 2) := by
  have hc : M.c ≠ 0 := h.1
  have heq := equation M h hz
  have hinv : M.y z * (M.y z)⁻¹ = 1 := mul_inv_cancel₀ hy
  have hu : M.u z = -M.x z / M.y z := by simp [Mdl.u, hz]
  have hw : M.w z = -1 / M.y z := by simp [Mdl.w, hz]
  have hx := hasDerivAt_x_of_not_mem_lattice M h hz
  have hyd := hasDerivAt_y M h hz
  have hdu : HasDerivAt (fun t => -M.x t / M.y t)
      ((-(M.c * (2 * M.y z + M.ι.symm M.W.a₁ * M.x z + M.ι.symm M.W.a₃)) * M.y z - (-M.x z) * (M.c * (3 * M.x z ^ 2 + 2 * M.ι.symm M.W.a₂ * M.x z + M.ι.symm M.W.a₄ - M.ι.symm M.W.a₁ * M.y z))) / M.y z ^ 2) z := hx.neg.div hyd hy
  have hdw : HasDerivAt (fun t => -1 / M.y t) ((0 * M.y z - (-1) * (M.c * (3 * M.x z ^ 2 + 2 * M.ι.symm M.W.a₂ * M.x z + M.ι.symm M.W.a₄ - M.ι.symm M.W.a₁ * M.y z))) / M.y z ^ 2) z :=
    (hasDerivAt_const z (-1 : ℂ)).div hyd hy
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, hw]
    linear_combination (-(M.y z)⁻¹ ^ 3) * heq +
      ((M.y z)⁻¹ * (M.y z * (M.y z)⁻¹ + 1) + M.ι.symm M.W.a₁ * M.x z * (M.y z)⁻¹ ^ 2 +
        M.ι.symm M.W.a₃ * (M.y z)⁻¹ ^ 2) * hinv
  · rw [(u_ev M hz).deriv_eq, hdu.deriv, hu, hw]
    linear_combination (-3 * M.c * (M.y z)⁻¹ ^ 2) * heq +
      (M.c * (M.y z * (M.y z)⁻¹ + 1) + M.c * M.ι.symm M.W.a₁ * M.x z * (M.y z)⁻¹ +
        2 * M.c * M.ι.symm M.W.a₃ * (M.y z)⁻¹) * hinv
  · rw [(w_ev M hz).deriv_eq, hdw.deriv, hu, hw]
    linear_combination (-M.c * M.ι.symm M.W.a₁ * (M.y z)⁻¹) * hinv
end GlobalTheory.MomOne.UW
