-- Prove2me | solution 1 for PI.VolStabSW.intA_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:50:14.115785+00:00
-- url     : https://prove2.me/submissions/e7a470bd-0ab0-44df-8910-a7a71f6b19c6

import Mathlib
import Definitions.hex_2b.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHL
import Definitions.hex_c7.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensVDx
import Definitions.hex_e2.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensHH
import Theorems.hex_0f.hex_4f.Thm_PI_VolStabSW_PositiveNearLattice_crd_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {b v}
namespace PI.VolStabSW
theorem _root_.solution (e : E) (h : ∀ m, algebraMap F (Fv F v) (b.repr e m) ∈ v.adicCompletionIntegers F) :
    intA b v (inclR (Fv F v) e) := fun m => by
  have := PositiveNearLattice.crd_incl b (Fv F v) e m
  simp only [PositiveNearLattice.crd] at this
  rw [this]
  exact h m
end PI.VolStabSW
