-- Prove2me | solution 1 for PIW.MassDataColumns.stAdaptQ_of_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:00:51.278968+00:00
-- url     : https://prove2.me/submissions/5d1e32f4-2400-4955-bea9-ab67ed20e808

import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
import Definitions.hex_21.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HSubCmp
import Definitions.hex_9d.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCountStepOfModels
import Definitions.hex_a9.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfFrameBasis
import Definitions.hex_b5.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfAdapted
import Definitions.hex_c6.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSsubIffSG
import Definitions.hex_5d.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdapt
import Theorems.hex_05.hex_d2.Thm_PIW_MassDataColumns_vecAt_pe
import Theorems.hex_d3.hex_b4.Thm_PIW_MassDataColumns_dlH_pe
import Theorems.hex_78.hex_df.Thm_PIW_MassDataColumns_not_isW_pe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (u : D.what₂.Word) (p : TypX X) (h : SplitBasisAdaptedFrame X u p) : StAdaptQ X u p := by
  obtain ⟨θ, hθ, Q, l, hl, h1, h2, hL⟩ := h
  refine ⟨θ, hθ, Q, fun b => l (pe b), fun b => hl _ (not_isW_pe b), fun b => ?_, fun b => ?_, hL⟩
  · have h := h1 (pe b) (not_isW_pe b)
    rwa [vecAt_pe] at h
  · have h := h2 (pe b) (not_isW_pe b)
    rwa [vecAt_pe, dlH_pe] at h
end PIW.MassDataColumns
