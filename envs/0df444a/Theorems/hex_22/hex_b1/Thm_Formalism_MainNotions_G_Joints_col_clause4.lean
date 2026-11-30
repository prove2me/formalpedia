-- Prove2me | Theorems.hex_22.hex_b1.Thm_Formalism_MainNotions_G_Joints_col_clause4
-- name    : Formalism.MainNotions.G.Joints.col_clause4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:51:43.728138+00:00
-- url     : https://prove2.me/theorems/22b15f22-fc0e-44ae-bca1-1aed78be36b4
-- title:
--   Joints: col clause4
-- statement:
--   The Joints construction uses the col clause4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L764-L767
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L764-L767

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.col_clause4 {N r : ℕ} {LL : Letters (Fin N)} {d : Fin N → ℕ} (P : PPath r N LL d) (c : ℤ)
    (hc : 1 ≤ c) (i : Fin (N + 1)) : P.h i c ≤
      (Finset.univ.filter fun j : Fin N => j.val < i.val ∧ LL.vec j = true ∧ IsUsed P.mu c j).card := by sorry
