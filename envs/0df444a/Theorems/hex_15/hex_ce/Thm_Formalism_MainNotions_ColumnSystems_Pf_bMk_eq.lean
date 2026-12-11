-- Prove2me | Theorems.hex_15.hex_ce.Thm_Formalism_MainNotions_ColumnSystems_Pf_bMk_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.bMk_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:58:06.009484+00:00
-- url     : https://prove2.me/theorems/15cec45e-8251-5558-aab1-0c0f5ac72d12
-- title:
--   Pf: b Mk eq
-- statement:
--   The Pf construction uses the b Mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L150-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopOddNeEndAny.lean#L150-L171

import Definitions.hex_3f.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultMk
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.bMk_eq (C0 CE1 CE2 : ℝ) (β : GlobalTheory X) (j : Fin (numSeg X.TT)) :
    (∑ i : Fin (segS X.TT j), (β j).sg i • ((Finsupp.single ((topStart X j, true), 0) (X.p ^ segG X.TT j) +
        Finsupp.single ((topOdd X j i, false), 0) ((X.seg C0 CE1 CE2 j).P X.p i) : MonH X))) +
    ((∑ i : Fin (segS X.TT j), ∑ c : Fin X.m, (β j).rz i c.succ • ((Finsupp.single ((topOdd X j i, true), c.succ) 1 +
        Finsupp.single ((topStart X j, true), 0) (X.p ^ (segDists X.TT j).get i) : MonH X))) +
    ((∑ i : Fin (segS X.TT j), (β j).ry i 0 • ((Finsupp.single ((topStart X j, true), 0) (X.p ^ (segDists X.TT j).get i) +
        Finsupp.single ((topOdd X j i, false), 0) 1 : MonH X))) +
      Finsupp.single ((topStart X j, true), 0) (X.c * (X.m * (X.p ^ segG X.TT j - 1))))) = bMk C0 CE1 CE2 X β j := by sorry
