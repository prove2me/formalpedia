-- Prove2me | solution 1 for MassDataLevelSSteps.LatTop.isOpen_kloc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:02.324284+00:00
-- url     : https://prove2.me/submissions/69c31c51-2efb-4a18-9fb1-ab8de374564e

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Theorems.hex_07.hex_39.Thm_MassDataLevelSSteps_LatTop_isOpen_latLoc
import Theorems.hex_88.hex_57.Thm_MassDataLevelSSteps_LatTop_isOpen_matStab
import Theorems.hex_c2.hex_e3.Thm_MassDataLevelSSteps_LatTop_kloc_eq
import Theorems.hex_82.hex_a0.Thm_MassDataLevelSSteps_LatTop_isCompact_latLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
variable (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.span E (L : Set (Fin n → E)) = ⊤)
  (hfg : L.FG)
include hL hfg
namespace MassDataLevelSSteps.LatTop
theorem _root_.solution : IsOpen (Kloc (E := E) v (L : Set (Fin n → E)) : Set (GL (Fin n) (Fv F v ⊗[F] E))) := by
  rw [kloc_eq]
  have hS := isOpen_matStab (isCompact_latLoc v L hfg) (isOpen_latLoc v L hL)
  exact (hS.preimage Units.continuous_val).inter (hS.preimage Units.continuous_coe_inv)
end MassDataLevelSSteps.LatTop
