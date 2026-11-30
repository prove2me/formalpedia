-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.l_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:28:37.252972+00:00
-- url     : https://prove2.me/submissions/47c5e526-87f1-452a-8dd2-f9a696d12755

import Mathlib
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Theorems.hex_3a.hex_21.Thm_CrystallineSemistableComparison_PAlg_frob_bijective
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution {x : A.W} (h : (l : A.W) * x = 0) : x = 0 := by
  rcases subsingleton_or_nontrivial A.A with h' | h'
  · have := A.subsingleton_W_of_subsingleton_A
    exact Subsingleton.elim _ _
  · have := A.charP
    ext i
    have e := congrArg (fun w : A.W => w.coeff (i + 1)) ((mul_comm _ _).trans h)
    simp only [WittVector.mul_charP_coeff_succ, WittVector.zero_coeff] at e
    rw [WittVector.zero_coeff]
    exact A.frob_bijective.1 (e.trans (map_zero A.frob).symm)
end CrystallineSemistableComparison.PAlg
