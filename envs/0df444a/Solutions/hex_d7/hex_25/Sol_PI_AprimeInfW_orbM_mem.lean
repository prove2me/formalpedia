-- Prove2me | solution 1 for PI.AprimeInfW.orbM_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:02:24.695474+00:00
-- url     : https://prove2.me/submissions/ad6270dc-1b37-4b7d-8de9-3e8fdd59f23e

import Mathlib
import Definitions.hex_5a.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushLF
import Definitions.hex_a2.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushSupp
import Theorems.hex_0d.hex_37.Thm_PI_AprimeInfW_gramR_smul
import Theorems.hex_4b.hex_5b.Thm_PI_AprimeInfW_gramR_ratTup
import Theorems.hex_d3.hex_74.Thm_PI_AprimeInfW_linIndep_of_isUnit_det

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
open scoped TensorProduct
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Matrix
namespace PI.AprimeInfW
theorem _root_.solution {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)
    (hT : ∀ i j, X.B.I.cm.sig (gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u')) j i) =
      gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u')) i j)
    (hd : (gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u'))).det ≠ 0) (g : HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) :
    orbM X u' g ∈ FbI X u' hT := by
  have e : gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (orbM X u' g) =
      ((TI X u' hT : HermR _ _ _) : Matrix _ _ _) := by
    rw [orbM, gramR_smul, gramR_ratTup]
    rfl
  refine ⟨e, ?_⟩
  apply linIndep_of_isUnit_det (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J
  rw [e]
  have e2 := RingHom.map_det (inclR (F := X.B.I.F) (E := X.B.I.E) (Ainf X.B.I.F))
    (gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u')))
  rw [RingHom.mapMatrix_apply] at e2
  show IsUnit ((gramE X.B.I.cm.sig X.B.I.J (tupH (frameOf X u'))).map (inclR (Ainf X.B.I.F))).det
  rw [← e2]
  exact (isUnit_iff_ne_zero.2 hd).map _
end PI.AprimeInfW
