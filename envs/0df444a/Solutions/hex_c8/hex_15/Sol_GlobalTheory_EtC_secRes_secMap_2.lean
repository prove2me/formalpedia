-- Prove2me | solution 2 for GlobalTheory.EtC.secRes_secMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:31:58.559294+00:00
-- url     : https://prove2.me/submissions/1d5d4981-0fff-407f-8682-e5e9746b1dea

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_f9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFlatEtaleSheafBiprod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
noncomputable section
theorem solution {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (a : Sec F U) :
    Sec.res g (Sec.map φ a) = Sec.map φ (Sec.res g a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
