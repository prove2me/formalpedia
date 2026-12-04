-- Prove2me | solution 1 for GlobalTheory.HL.CosetConst.pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:25:37.380497+00:00
-- url     : https://prove2.me/submissions/d381f117-98bc-425b-b930-afa33927aa2c

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameRowSameCosetScalarCorankOneStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCoset
import Theorems.hex_df.hex_e4.Thm_Formalism_L2_SG_Closed_TermFun_holds
import Theorems.hex_9b.hex_d0.Thm_Formalism_L2_SG_PairVal_ptOf_spec
import Theorems.hex_fb.hex_bb.Thm_Formalism_L2_SG_Pf_cell_point_unique_of_term_fun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.CosetConst
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace GlobalTheory.HL.CosetConst
theorem _root_.solution (t₀ t : TauC Y u u') (hrl : t.relevant ↔ t₀.relevant) (hat : ∀ w, t.toTerm.atPt w ↔ t₀.toTerm.atPt w) :
    Formalism.L2.SG.PairVal.ptOf t.toTerm = Formalism.L2.SG.PairVal.ptOf t₀.toTerm := by
  have hCP := Formalism.L2.SG.Pf.cell_point_unique_of_term_fun (Formalism.L2.SG.Closed.TermFun_holds D u u') (Y.rowsOK u)
  by_cases hx : ∃ w, t₀.toTerm.atPt w ∧ t₀.toTerm.relevant
  · have hx' : ∃ w, t.toTerm.atPt w ∧ t.toTerm.relevant := by
      obtain ⟨w, hw, hr⟩ := hx
      exact ⟨w, (hat w).2 hw, hrl.2 hr⟩
    exact hCP t₀.toTerm _ _ ((hat _).1 (Formalism.L2.SG.PairVal.ptOf_spec t.toTerm hx'))
      (Formalism.L2.SG.PairVal.ptOf_spec t₀.toTerm hx)
  · have hx' : ¬ ∃ w, t.toTerm.atPt w ∧ t.toTerm.relevant := by
      rintro ⟨w, hw, hr⟩
      exact hx ⟨w, (hat w).1 hw, hrl.1 hr⟩
    unfold Formalism.L2.SG.PairVal.ptOf
    rw [dif_neg hx, dif_neg hx']
end GlobalTheory.HL.CosetConst
