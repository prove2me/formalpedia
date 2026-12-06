-- Prove2me | Theorems.hex_23.hex_58.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_Div_CochLie_isRoot_conj
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.isRoot_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:39.603006+00:00
-- url     : https://prove2.me/theorems/2358b3d8-e2fd-56a3-85bd-dd46a23a11e6
-- title:
--   Coch Lie: is Root conj
-- statement:
--   The Coch Lie construction uses the is Root conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L93-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/PCocharToLie.lean#L93-L99

import Definitions.hex_07.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_StCochar
import Definitions.hex_7d.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_PCocharToLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.Div PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie

theorem PositivityTheory.AutomorphicGaloisHodgeTate.Div.CochLie.isRoot_conj {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (P : Matrix ι ι K) (hP : IsUnit P.det)
    (d : ι → K) (j : ι) : (P * Matrix.diagonal d * P⁻¹).charpoly.IsRoot (d j) := by sorry
