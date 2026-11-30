-- Prove2me | Theorems.hex_3f.hex_4f.Thm_Formalism_MainNotions_G_Joints_strip_count
-- name    : Formalism.MainNotions.G.Joints.strip_count
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:21:19.77417+00:00
-- url     : https://prove2.me/theorems/3f4f7039-87b1-5f76-a00d-f15bb5e183fb
-- title:
--   Joints: strip count
-- statement:
--   The Joints construction uses the strip count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L506-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L506-L534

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

theorem Formalism.MainNotions.G.Joints.strip_count {n : ℕ} {nu mu : Fin n → ℤ} {b : ℕ} (hs : HStrip nu mu b) (hd : Dominant mu) (Rg : Finset ℤ)
    (hR : ∀ a c, nu a < c → c ≤ mu a → c ∈ Rg) (q : ℤ → Prop) [DecidablePred q]
    (hq : ∀ c, q c ↔ ∃ a, nu a < c ∧ c ≤ mu a) :
    (Rg.filter q).card = b := by sorry
