-- Prove2me | solution 1 for PI.AmpOrbQuot.theta_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:46:15.732156+00:00
-- url     : https://prove2.me/submissions/78fe140d-cbe9-4765-af44-f1a999db9802

import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Theorems.hex_89.hex_75.Thm_PI_AmpOrbQuot_Phi_lt_top
import Theorems.hex_6b.hex_46.Thm_PI_AmpOrbQuot_Phi_ne_zero
import Theorems.hex_bc.hex_14.Thm_PI_AmpOrbQuot_Eset_exists
import Theorems.hex_0c.hex_96.Thm_PI_AmpOrbQuot_lint_ind
import Theorems.hex_99.hex_8f.Thm_PI_AmpOrbQuot_theta_norm_A

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology Set
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
variable (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μR : Measure (Mt k r)) (K : ℕ → Set (Mt k r))
variable {g μR K}
namespace PI.AmpOrbQuot
theorem _root_.solution (hg : g ∈ UH (Hpk k r)) (hμ : IsHaarOn (RStab k r g) μR) (hKc : ∀ m, IsCompact (K m))
    (hKi : ∀ x, ∃ m, x ∈ interior (K m)) {y : PairSp k r} (hy : y.1.2 ∈ NS k r) :
    ∫⁻ a, theta g μR K (stabAct g (Matrix.of a)⁻¹ y) ∂μR = 1 := by
  have hK : ∀ m, IsClosed (K m) := fun m => (hKc m).isClosed
  obtain ⟨m0, hm0⟩ := hKi y.1.2
  obtain ⟨m, hm⟩ := Eset_exists ⟨m0, Phi_ne_zero hg hμ m0 hm0⟩
  rw [theta_norm_A hg hμ hK hm, lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hm.1), lint_ind y hK m]
  exact ENNReal.mul_inv_cancel hm.1 (Phi_lt_top hg hμ hKc m hy).ne
end PI.AmpOrbQuot
