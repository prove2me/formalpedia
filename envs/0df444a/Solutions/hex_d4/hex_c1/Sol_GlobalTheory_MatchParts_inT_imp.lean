-- Prove2me | solution 1 for GlobalTheory.MatchParts.inT_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:52.414307+00:00
-- url     : https://prove2.me/submissions/a5eb6956-5b39-4330-93ed-2aad33a990f9

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosedStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TxCosetCriterionStatement
import Definitions.hex_32.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaRecognitionMatchedPartsDimEq
import Theorems.hex_2c.hex_f2.Thm_GlobalTheory_MatchParts_inT_of_inG
import Theorems.hex_52.hex_3a.Thm_GlobalTheory_MatchParts_inG_imp
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_T_degenerationData_torsion_structure_algClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
open GlobalTheory GlobalTheory.MatchParts
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  {N N' : NumD C} {q : QuadraticMap ℤ N.X ℝ} {q' : QuadraticMap ℤ N'.X ℝ} {n g g' : ℕ}
namespace GlobalTheory.MatchParts
theorem _root_.solution (hn : n.Prime) (ho : Odd n) (h1 : ‖(n : C)‖ = 1) (hI : N.Int q) (hI' : N'.Int q')
    (hT : N.Tors n g) (hT' : N'.Tors n g') (μ : Match N N' n) (j : ℕ) (p : N.QT (n ^ j)) (p' : N'.QT (n ^ j))
    (h : μ.r _ p p') (hp : N.InT p) : N'.InT p' := by
  have h0 : (n : C) ≠ 0 := fun e => by simp [e] at h1
  exact inT_of_inG μ j (fun p p' h => inG_imp hn ho h1 hI' hI hT' hT (flip μ) j p' p h)
    (fun p => ((GlobalTheory.T.degenerationData_torsion_structure_algClosed C N n g h0 hT j).2.2.2.2.1 p).2)
    (fun p => ((GlobalTheory.T.degenerationData_torsion_structure_algClosed C N' n g' h0 hT' j).2.2.2.2.1 p).1) p p' h hp
end GlobalTheory.MatchParts
