-- Prove2me | solution 1 for PI.AprimeInfW.CDX.rel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:25:08.797567+00:00
-- url     : https://prove2.me/submissions/c3035816-1fce-417a-b6d7-4f4ac8afb102

import Mathlib
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8c.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHaar
import Definitions.hex_99.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensEx
import Theorems.hex_69.hex_7e.Thm_PI_AprimeInfW_CDX_psiC_val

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
open MeasureTheory Topology Metric Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped ENNReal
open PI.AprimeInfW.CDX
variable {n : ℕ} (ε : Fin n → Bool)
namespace PI.AprimeInfW.CDX
theorem _root_.solution (g : Formalism.REAL.UJ ε) (x : gLie ε) :
    HcS.BasicNotions.UpqT.mat (phiC ε g) * ((1 + 1) - (psiC ε x).1) =
        (1 + 1) + (psiC ε x).1 ↔
      (((g : (Matrix (Fin n) (Fin n) ℂ)ˣ)) : Matrix (Fin n) (Fin n) ℂ) *
          (2 - unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) =
        2 + unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool)) := by
  have e1 : HcS.BasicNotions.UpqT.mat (phiC ε g) = rA ε (((g : (Matrix (Fin n) (Fin n) ℂ)ˣ)) : Matrix (Fin n) (Fin n) ℂ) :=
    phiF_mat ε g
  rw [e1, psiC_val, one_add_one_eq_two, ← map_ofNat (rA ε) 2, ← map_sub, ← map_mul, ← map_add,
    (rA ε).injective.eq_iff]
end PI.AprimeInfW.CDX
