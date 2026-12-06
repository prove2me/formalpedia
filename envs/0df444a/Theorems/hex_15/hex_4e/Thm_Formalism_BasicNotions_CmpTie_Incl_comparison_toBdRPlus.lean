-- Prove2me | Theorems.hex_15.hex_4e.Thm_Formalism_BasicNotions_CmpTie_Incl_comparison_toBdRPlus
-- name    : Formalism.BasicNotions.CmpTie.Incl.comparison_toBdRPlus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:56:07.636433+00:00
-- url     : https://prove2.me/theorems/154efff0-40e0-5239-b5b5-060e558d9eee
-- title:
--   Incl: comparison to Bd RPlus
-- statement:
--   The Incl construction uses the comparison to Bd RPlus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LeafMain.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/LeafMain.lean#L12-L18

import Definitions.hex_1f.hex_91.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCZero
import Definitions.hex_d0.hex_10.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_JOCBounded
import Definitions.hex_f5.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LeafMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]

theorem Formalism.BasicNotions.CmpTie.Incl.comparison_toBdRPlus (x : Reformulated.AutPerF.Acris l (Cmp6.OC l)) :
    Cmp6.cP l (Reformulated.AutPerF.Acris.toBdRPlus l (Cmp6.OC l) x) = ACris.iota ℂ_[l] l (Cmp6.cA l x) := by sorry
