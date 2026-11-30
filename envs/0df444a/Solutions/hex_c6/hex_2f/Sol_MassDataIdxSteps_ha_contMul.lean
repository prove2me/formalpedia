-- Prove2me | solution 1 for MassDataIdxSteps.ha_contMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:55:14.705329+00:00
-- url     : https://prove2.me/submissions/1867b94a-b84a-4d95-a645-741472beabbb

import Mathlib
import Definitions.hex_7b.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MeasBAll
import Definitions.hex_2a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TensTopRing
import Theorems.hex_a9.hex_8b.Thm_MassDataIdxSteps_tens_topRing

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
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) :
    ContinuousMul (HA (Fv F v) σ J) := by
  haveI := tens_topRing (F := F) (E := E) v
  first
    | infer_instance
    | (unfold HA; infer_instance)
    | (show ContinuousMul (HR (Fv F v) σ J); infer_instance)
end MassDataIdxSteps
