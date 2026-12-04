-- Prove2me | solution 1 for GlobalTheory.DiagLiftFix.resS_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:24:28.074375+00:00
-- url     : https://prove2.me/submissions/5b31497b-2625-4c42-a2d7-02f2da240cae

import Mathlib
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DiagonalPaddingLift
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserAction
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DiagLiftFix
variable {D : D7} {a e : AE D} {P : Finset (Pl D.host.E)} {PP : Pl D.host.E}
namespace GlobalTheory.DiagLiftFix
theorem _root_.solution {x y : AE D} (hx : toEAf D x ∈ Formalism.L2.Herm.intAf D.host.F D.host.E)
    (hy : toEAf D y ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (h : x * y = 0) (Q : Pl D.host.E)
    (h1 : resS D.host.F Q ⟨_, hx⟩ = 1) : resS D.host.F Q ⟨_, hy⟩ = 0 := by
  have hxy : (⟨_, hx⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) * ⟨_, hy⟩ = 0 := by
    apply Subtype.ext
    show toEAf D x * toEAf D y = 0
    rw [← map_mul, h, map_zero]
  have h2 := congrArg (resS D.host.F Q) hxy
  rw [map_mul, map_zero, h1, one_mul] at h2
  exact h2
end GlobalTheory.DiagLiftFix
