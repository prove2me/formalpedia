-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UsCost.gaXi_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:30:41.847557+00:00
-- url     : https://prove2.me/submissions/ff16c376-036e-4119-9256-490fc4f81ed9

import Definitions.hex_2e.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCost_LetterSize
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_ad.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCost_Smooth
import Theorems.hex_75.hex_7d.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_mul
import Theorems.hex_6a.hex_dc.Thm_PI_UnitaryGroupMassFormula_UsCost_mMap_sm
import Theorems.hex_7f.hex_f8.Thm_P2M_RH_PI_UnitaryGroupMassFormula_UsCost_det_zjH_ne_3b4c561a80972532
import Theorems.hex_e9.hex_8a.Thm_PI_UnitaryGroupMassFormula_UsCost_zjH_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UsCost
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞} {x₀ : X}
variable {k p s ρ : ℕ} {σ : Equiv.Perm (Fin p)} {d : Fin p → ℂ}
namespace PI.UnitaryGroupMassFormula.UsCost
theorem _root_.solution (hd : ∀ i, d i ≠ 0) (ξ : Xi k p s ρ σ) (γ : B.Mat k ρ) {Z : G.Mat s} (hZ : G.detM Z ≠ 0) :
    ContDiffAt ℝ n (fun Z' : G.Mat s => gaXi k ρ σ d ξ Z' γ) Z := by
  have hz := zjH_sm (n := n) (d := d) ξ.2 Z
  simp only [gaXi]
  exact sm_mul (sm_mul contDiffAt_const (mMap_sm hz (det_zjH_ne hd ξ.2 hZ) γ)) contDiffAt_const
end PI.UnitaryGroupMassFormula.UsCost
