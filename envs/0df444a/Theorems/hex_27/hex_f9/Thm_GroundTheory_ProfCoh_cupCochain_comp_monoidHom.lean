-- Prove2me | Theorems.hex_27.hex_f9.Thm_GroundTheory_ProfCoh_cupCochain_comp_monoidHom
-- name    : GroundTheory.ProfCoh.cupCochain_comp_monoidHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:13.801805+00:00
-- url     : https://prove2.me/theorems/27f9fa22-f3f4-5d29-b787-f70eba356615
-- title:
--   Prof Coh: cup Cochain comp monoid Hom
-- statement:
--   The Prof Coh construction uses the cup Cochain comp monoid Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L195-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/MackeyCup.lean#L195-L201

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

theorem GroundTheory.ProfCoh.cupCochain_comp_monoidHom (ι : H →* G) {A B : Rep.{u} k G} {r s n : ℕ} (h : r + s = n)
    (F : (Fin r → G) → A) (E : (Fin s → G) → B) (τ : Fin n → H) :
    cupCochain h F E (⇑ι ∘ τ) =
      cupCochain (G := H) (A := Rep.res ι A) (B := Rep.res ι B) h (fun σ => F (⇑ι ∘ σ))
        (fun σ => E (⇑ι ∘ σ)) τ := by sorry
