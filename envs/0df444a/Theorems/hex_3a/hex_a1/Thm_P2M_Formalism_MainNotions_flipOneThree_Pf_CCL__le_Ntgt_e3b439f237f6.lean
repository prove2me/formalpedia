-- Prove2me | Theorems.hex_3a.hex_a1.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__le_Ntgt_e3b439f237f6
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__le_Ntgt_e3b439f237f6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:05:12.590127+00:00
-- url     : https://prove2.me/theorems/3aa10984-20ba-5542-85f8-7839e41d8326
-- title:
--   P2 M Formalism Main Notions flip One Three Pf CCL  le Ntgt e3b439f237f6: P2 M Formalism Main Notions flip One Three Pf CCL  le Ntgt e3b439f237f6
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf CCL  le Ntgt e3b439f237f6 construction uses the P2 M Formalism Main Notions flip One Three Pf CCL  le Ntgt e3b439f237f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L129-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L129-L143

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__le_Ntgt_e3b439f237f6 (t c : ℕ) (e : Edge R.W R.Qq (m + 1)) :
    CCL' R lam0 t c e ≤ Ntgt p n' R.ι R.σ R.w 1 lam0 t e.tgt := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«CCL'_le_Ntgt» := P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__le_Ntgt_e3b439f237f6
