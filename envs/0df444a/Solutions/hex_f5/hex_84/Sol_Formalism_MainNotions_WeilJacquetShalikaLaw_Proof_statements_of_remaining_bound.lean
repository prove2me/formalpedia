-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.statements_of_remaining_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:26:27.24888+00:00
-- url     : https://prove2.me/submissions/8a1d91e1-9eee-4f5e-b614-62bc5b27a014

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ba.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_StatementsOfRemainingBound
import Theorems.hex_41.hex_04.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_first_clause_cases
import Theorems.hex_0d.hex_8b.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_first_in_local_models
import Theorems.hex_0f.hex_d1.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_baseChange_preserves_unitary_of
import Theorems.hex_27.hex_25.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_zero_gain_of_no_served_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
variable {D : D7} {L : SizeData₂ D} {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
  {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {sp : ℝ}
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (W : TwLoc D Y) (hV : CmpV c Dx T W) (hA : admitted D L X Y K Dx T W lev Xe ce sp)
    (hR : DGamDef D → RestElse D Dx T sp) : Conclusion₂ D L X Y K c Dx T W lev Xe ce sp := by
  obtain ⟨hU, _, _, hNo, hC, hD⟩ := hA
  have hc := first_clause_cases hNo hC hD hR
  have hGt := first_in_local_models W hU
  exact ⟨baseChange_preserves_unitary_of W hV hGt hNo hc, zero_gain_of_no_served_orbit hc, hc, hGt⟩
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
