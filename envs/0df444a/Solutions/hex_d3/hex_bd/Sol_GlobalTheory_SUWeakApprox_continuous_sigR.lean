-- Prove2me | solution 1 for GlobalTheory.SUWeakApprox.continuous_sigR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:20:02.251749+00:00
-- url     : https://prove2.me/submissions/b8a1d1cc-6d66-4988-88f3-b2903ec6cc8c

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_9e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLocAdele
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalPointsUnitaryGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.SUWeakApprox
open Matrix
open Formalism.UG hiding sigR
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.SUWeakApprox
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    (σ : E →ₐ[F] E) : Continuous (sigR R σ) := by
  haveI : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  haveI : ContinuousAdd (R ⊗[F] E) := IsModuleTopology.toContinuousAdd R _
  exact IsModuleTopology.continuous_of_linearMap (Algebra.TensorProduct.map (AlgHom.id R R) σ).toLinearMap
end GlobalTheory.SUWeakApprox
