-- Prove2me | solution 1 for PI.AmpRootHaarW.rootCoords_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:03:06.999388+00:00
-- url     : https://prove2.me/submissions/d947b2ab-6df7-4779-a261-0cb65dd45172

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Theorems.hex_2e.hex_d2.Thm_PI_AmpRootHaarW_rstab_inj
import Theorems.hex_8a.hex_5c.Thm_PI_AmpRootHaarW_flagZ_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
namespace PI.AmpRootHaarW
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z')
    {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r))
    {p : Point ℂ (r + 1)} (hP : ZhatO k r z z' g = ptMat p) (hdet : (gramM k r z z' g).det ≠ 0) :
    Set.InjOn (rootCoords k r z p) {x : Mt k r | Matrix.of x ∈ RStab k r g} := by
  intro x hx y hy hxy
  have h1 := flagZ_eq hz hz' hg hP hx
  have h2 := flagZ_eq hz hz' hg hP hy
  have hfl : flagMat k r z (Matrix.of x) = flagMat k r z (Matrix.of y) := by
    show flagMat k r z x = flagMat k r z y
    rw [h1, h2]
    congr 1
    exact congrArg (vM (rootPat p)) hxy
  exact Matrix.of.injective (rstab_inj hz hz' hg hP hdet hx hy hfl)
end PI.AmpRootHaarW
