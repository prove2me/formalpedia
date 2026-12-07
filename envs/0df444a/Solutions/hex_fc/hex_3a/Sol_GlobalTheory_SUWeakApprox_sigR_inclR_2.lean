-- Prove2me | solution 2 for GlobalTheory.SUWeakApprox.sigR_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:53.348642+00:00
-- url     : https://prove2.me/submissions/524ab3eb-4b33-445c-8d48-706bcf7bebb3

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
theorem solution (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) (x : E) :
    sigR R σ (inclR (F := F) R x) = inclR (F := F) R (σ x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
