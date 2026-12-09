-- Prove2me | Theorems.hex_27.hex_14.Thm_Formalism_MainNotions_ColumnSystems_Pf_wN_pos
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wN_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T17:41:58.975572+00:00
-- url     : https://prove2.me/theorems/271448f9-6d77-5252-aa37-f359e49ffc90
-- title:
--   Pf: w N pos
-- statement:
--   The Pf construction uses the w N pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean#L23-L23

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
variable {X : Loc}

theorem Formalism.MainNotions.ColumnSystems.Pf.wN_pos {v : VarH X} (h : (v.1.2 = true ∧ 1 ≤ v.2.val) ∨ (v.1.2 = false ∧ v.2.val < 1)) : wN X v = 1 := by sorry
