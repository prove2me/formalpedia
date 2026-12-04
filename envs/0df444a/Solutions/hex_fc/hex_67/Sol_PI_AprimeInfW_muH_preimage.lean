-- Prove2me | solution 1 for PI.AprimeInfW.muH_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:13.181709+00:00
-- url     : https://prove2.me/submissions/af5dd7ce-d1ba-4b82-8033-50e1119a631f

import Mathlib
import Definitions.hex_0b.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HaarUniqInf
import Definitions.hex_35.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbMSectMul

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
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)
namespace PI.AprimeInfW
theorem _root_.solution (μ : Measure (Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u')))
    [μ.IsMulLeftInvariant] (hne : μ ≠ 0)
    (h0 : Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u'))
    (S : Set (Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u'))) (hS : MeasurableSet S) :
    μ ((fun h => h0 * h) ⁻¹' S) = μ S := by
  have hm : μ.map (fun h => h0 * h) = μ := map_mul_left_eq_self μ h0
  have ha : AEMeasurable (fun h => h0 * h) μ := by
    by_contra hc
    rw [Measure.map_of_not_aemeasurable hc] at hm
    exact hne hm.symm
  rw [← Measure.map_apply_of_aemeasurable ha hS, hm]
end PI.AprimeInfW
