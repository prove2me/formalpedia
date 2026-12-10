-- Prove2me | Theorems.hex_24.hex_85.Thm_Formalism_MainNotions_ColumnSystems_Pf_softOK_hTop
-- name    : Formalism.MainNotions.ColumnSystems.Pf.softOK_hTop
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T20:41:03.310648+00:00
-- url     : https://prove2.me/theorems/24852858-99fd-5d31-b499-94077cc1f5af
-- title:
--   Pf: soft OK h Top
-- statement:
--   The Pf construction uses the soft OK h Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopKeyFormSelfSoft.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TopKeyFormSelfSoft.lean#L102-L110

import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Definitions.hex_00.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopKeyFormSelfSoft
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]

theorem Formalism.MainNotions.ColumnSystems.Pf.softOK_hTop (w : O) (x : X.TT) : SoftOK w (hTop O X x) 1 (hTop O X x) (dgH x) := by sorry
