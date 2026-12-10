-- Prove2me | Theorems.hex_0e.hex_85.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioD_X
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ioD_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:40:39.08165+00:00
-- url     : https://prove2.me/theorems/0e85ba7b-056d-5e36-90f7-137f3adf03ed
-- title:
--   Pf: io D X
-- statement:
--   The Pf construction uses the io D X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDScalLast.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IoDScalLast.lean#L13-L17

import Definitions.hex_30.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoBlockNeZero
import Definitions.hex_78.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDScalLast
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
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {O : Type} [CommRing O] [IsDomain O] (β : GlobalTheory X) (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.ioD_X (v : BVar (2 * segS X.TT j + 1) X.m (BDk C0 CE1 CE2 mu X β j).T.t) :
    ioD O C0 CE1 CE2 mu X β j (MvPolynomial.X v) =
      MvPolynomial.X (symVar C0 CE1 CE2 X j v) ^ symLev X.p C0 CE1 CE2 X j v := by sorry
