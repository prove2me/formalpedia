-- Prove2me | solution 1 for MassDataIdxSteps.adq_col_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:12:23.563136+00:00
-- url     : https://prove2.me/submissions/93615972-285b-4856-bc42-4f315da2dd76

import Definitions.hex_f9.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsProjectionOrth
import Definitions.hex_9d.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsCongruentMod
import Theorems.hex_20.hex_ab.Thm_MassDataIdxSteps_adq_ref_lat
import Theorems.hex_37.hex_78.Thm_MassDataIdxSteps_adq_col_cong
import Theorems.hex_b9.hex_10.Thm_MassDataIdxSteps_adq_inG_int
import Theorems.hex_db.hex_ab.Thm_MassDataIdxSteps_latCrd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hL : LatBasis X p θ (reindex₂ X p Q)) (t s : IdxD D) :
    adqCol X hb u p θ Q t s ∈ OvA X p := by
  have h1 := adq_inG_int (X := X) (p := p) (adq_col_cong X hb u p θ Q hθ hL t s)
  have h2 := ((latCrd_of (X := X) (p := p) (θ := θ) (Q := Q) hL _).mp (adq_ref_lat X hb u p t)).1 s
  have h3 := add_mem h1 h2
  rwa [sub_add_cancel] at h3
end MassDataIdxSteps
