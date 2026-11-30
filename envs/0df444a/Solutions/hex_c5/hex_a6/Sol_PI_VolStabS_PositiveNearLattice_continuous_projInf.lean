-- Prove2me | solution 1 for PI.VolStabS.PositiveNearLattice.continuous_projInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:22:06.305435+00:00
-- url     : https://prove2.me/submissions/850a0aff-c792-4053-a7f9-3fc860aea6bb

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Theorems.hex_a7.hex_97.Thm_PI_VolStabS_PositiveNearLattice_continuous_map_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open PI.VolStabS.PositiveNearLattice
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [FiniteDimensional F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
include b
namespace PI.VolStabS.PositiveNearLattice
theorem _root_.solution {M a : ℕ} :
    Continuous (projInf (F := F) (E := E) (M := M) (n := a)) :=
  continuous_pi fun x => continuous_pi fun i =>
    (continuous_map_tens b (fstA F) (by exact continuous_fst)).comp
      ((continuous_apply i).comp (continuous_apply x))
end PI.VolStabS.PositiveNearLattice
