-- Prove2me | solution 2 for MassDataMassesW.prjF_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:02.854933+00:00
-- url     : https://prove2.me/submissions/97c4ba46-8cb8-440d-83f6-85258f78371a

import Mathlib
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
open MassDataMassesW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
theorem solution (g : Hsub (AF F) σ J P) :
    ((prjF σ J P g : Hsub (Af F) σ J P) : HA (Af F) σ J) = (splitA σ J (g : HA (AF F) σ J)).2 := by 
  rfl
