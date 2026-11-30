-- Prove2me | solution 1 for MassDataIdxSteps.stTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:06:29.784793+00:00
-- url     : https://prove2.me/submissions/e9621906-80fe-4b3a-b981-141929a20c1e

import Mathlib
import Definitions.hex_7b.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MeasBAll
import Definitions.hex_2a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TensTopRing
import Theorems.hex_a9.hex_8b.Thm_MassDataIdxSteps_tens_topRing
import Theorems.hex_c6.hex_2f.Thm_MassDataIdxSteps_ha_contMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (p : TypX X) : StTop X p := by
  refine ⟨ha_contMul _ _ _, ?_⟩
  first
    | exact ⟨rfl⟩
    | (unfold HAp HA; infer_instance)
    | (haveI := tens_topRing (F := X.B.I.F) (E := X.B.I.E) p.1; unfold HAp HA; infer_instance)
end MassDataIdxSteps
