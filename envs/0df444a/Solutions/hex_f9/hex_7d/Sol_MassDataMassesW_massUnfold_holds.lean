-- Prove2me | solution 1 for MassDataMassesW.massUnfold_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:50:23.754941+00:00
-- url     : https://prove2.me/submissions/e97e5bff-02eb-42d3-95a1-32160043b739

import Mathlib
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
import Definitions.hex_20.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MassUnfoldHolds
import Theorems.hex_c6.hex_7b.Thm_MassDataMassesW_isCMExt_of_cmData
import Theorems.hex_a0.hex_ef.Thm_MassDataMassesW_isHermND_of_setting
import Theorems.hex_af.hex_9f.Thm_MassDataMassesW_massUnfold_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Set
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
open MassDataMassesW
namespace MassDataMassesW
theorem _root_.solution : MassUnfold := by
  intro D X u hT _hc _hK hKo hfin 𝓕 h𝓕
  haveI : FiniteDimensional X.B.I.F X.B.I.E :=
    Module.finite_of_finrank_pos (by rw [X.B.I.cm.deg2]; norm_num)
  have hU : MeasurableSet ((KH X u : Subgroup ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) :
      Set ↥(Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) :=
    (hKo.preimage continuous_subtype_val).measurableSet
  exact massUnfold_gen X.B.I.cm.sig X.B.I.J (frameOf X u) (isCMExt_of_cmData X.B.I.cm)
    (isHermND_of_setting X) (X.measW u) hT (KH X u) hU hfin 𝓕 h𝓕
end MassDataMassesW
