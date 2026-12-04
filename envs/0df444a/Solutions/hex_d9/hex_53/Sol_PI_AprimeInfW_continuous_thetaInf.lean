-- Prove2me | solution 1 for PI.AprimeInfW.continuous_thetaInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:05:32.243927+00:00
-- url     : https://prove2.me/submissions/52dd246c-bc0b-4754-b8df-c99a56bc5904

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarMapContDiffAtBase
import Definitions.hex_b8.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_StdConjExOfWitt
import Definitions.hex_67.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ContinuousThetaInf
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of
import Theorems.hex_a3.hex_bf.Thm_PI_AprimeInfW_thetaInf_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
namespace PI.AprimeInfW
theorem _root_.solution {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F) :
    Continuous (PI.AprimeInfU.thetaInf X v) := by
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  let σ : Ainf X.B.I.F →+* ℂ := PI.AprimeInfU.evInf X v
  have hσ : Continuous σ :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous.comp (continuous_apply v)
  let φl : (Ainf X.B.I.F ⊗[X.B.I.F] X.B.I.E) →ₛₗ[σ] ℂ :=
    { toFun := PI.AprimeInfU.thetaInf X v
      map_add' := map_add _
      map_smul' := fun a y => by
        rw [Algebra.smul_def, map_mul, smul_eq_mul]
        congr 1
        show PI.AprimeInfU.thetaInf X v (a ⊗ₜ[X.B.I.F] (1 : X.B.I.E)) = _
        rw [thetaInf_tmul, map_one, mul_one] }
  exact IsModuleTopology.continuous_of_linearMapₛₗ hσ φl
end PI.AprimeInfW
