-- Prove2me | Theorems.hex_0b.hex_5a.Thm_GroundTheory_ProfCoh_cupCochain_neg_right
-- name    : GroundTheory.ProfCoh.cupCochain_neg_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:46.057739+00:00
-- url     : https://prove2.me/theorems/0b5aeecc-a8e7-5d2c-8e6b-7947db9df23f
-- title:
--   Prof Coh: cup Cochain neg right
-- statement:
--   The Prof Coh construction uses the cup Cochain neg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L219-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L219-L222

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
omit [Group H]

theorem GroundTheory.ProfCoh.cupCochain_neg_right {A B : Rep.{u} k G} {r s n : ℕ} (h : r + s = n)
    (F : (Fin r → G) → A) (E : (Fin s → G) → B) (σ : Fin n → G) :
    cupCochain h F (fun τ => -E τ) σ = -cupCochain h F E σ := by sorry
