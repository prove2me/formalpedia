-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.idem_JJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:12:19.383432+00:00
-- url     : https://prove2.me/submissions/8979aae3-7945-48b2-bfae-a0cd33a99537

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r j : ℕ}
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution (hjn : j ≤ n) (hjr : j ≤ r) (a b : Fin j) :
    idem k r n j (Fin.castLE hjn a) (Fin.castLE hjr b) = if a = b then 1 else 0 := by
  simp only [idem, Matrix.of_apply, Fin.coe_castLE]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (Fin.ext h'.1)
end PositivityTheory.Rg.Ming.CoreX
