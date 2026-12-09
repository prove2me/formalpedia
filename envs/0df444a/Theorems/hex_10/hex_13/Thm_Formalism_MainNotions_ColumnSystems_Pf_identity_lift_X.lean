-- Prove2me | Theorems.hex_10.hex_13.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_X
-- name    : Formalism.MainNotions.ColumnSystems.Pf.identity_lift_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:01:14.482685+00:00
-- url     : https://prove2.me/theorems/1013a191-a006-54b5-bee5-8fe04a1d9d61
-- title:
--   Pf: identity lift X
-- statement:
--   The Pf construction uses the identity lift X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L86-L93

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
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
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O]

theorem Formalism.MainNotions.ColumnSystems.Pf.identity_lift_X (w : O) (v : VarH X) :
    lift1 X O w (MvPolynomial.X v) = (w ^ wN X v) • (MvPolynomial.X v : RHH O X) := by sorry
