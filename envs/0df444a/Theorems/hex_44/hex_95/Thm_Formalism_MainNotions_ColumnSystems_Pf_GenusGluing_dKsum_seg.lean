-- Prove2me | Theorems.hex_44.hex_95.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_dKsum_seg
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.dKsum_seg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T04:53:36.319711+00:00
-- url     : https://prove2.me/theorems/44957076-54ae-5e89-a6b2-45794e7e2708
-- title:
--   Genus Gluing: d Ksum seg
-- statement:
--   The Genus Gluing construction uses the d Ksum seg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSum.lean#L252-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXSum.lean#L252-L264

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_91.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X} (L : LvDat C0 CE1 CE2 mu X β)
  (j : Fin (numSeg X.TT)) (y : Tx X.m (L.LL j))

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.dKsum_seg (h : Col.PH (L.LL j).vec (L.LL j).deg y.1.1.mu (nuS C0 CE1 CE2 mu X β j))
    (i : Fin (2 * segS X.TT j + 1)) :
    ∑ c ∈ colsS C0 CE1 CE2 mu X β j y.1.1.mu, dKS X j y.1.1.mu c i = (L.LL j).deg i := by sorry
