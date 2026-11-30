-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.tens_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:16.679835+00:00
-- url     : https://prove2.me/submissions/e5779330-9e5c-4c5f-b4bd-4871572dffac

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal RestrictedProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    (hE : Module.finrank F E = 2) : IsTopologicalRing (R ⊗[F] E) := by
  have : Module.Finite F E := Module.finite_of_finrank_eq_succ hE
  let b : Module.Basis (Fin 2) F E := Module.finBasisOfFinrankEq F E hE
  have : Module.Finite R (R ⊗[F] E) := Module.Finite.of_basis (Algebra.TensorProduct.basis R b)
  have : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  exact IsModuleTopology.isTopologicalRing R (R ⊗[F] E)
end Formalism.IndefR.Eqv.G5
