-- Prove2me | Theorems.hex_1e.hex_0c.Thm_GroundTheory_ProfCoh_partialProd_comp_monoidHom
-- name    : GroundTheory.ProfCoh.partialProd_comp_monoidHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:42.182538+00:00
-- url     : https://prove2.me/theorems/1e0c0aa6-41c1-59e2-a22a-9b0c71e251ab
-- title:
--   Prof Coh: partial Prod comp monoid Hom
-- statement:
--   The Prof Coh construction uses the partial Prod comp monoid Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean#L15-L22

import Mathlib
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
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
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]

theorem GroundTheory.ProfCoh.partialProd_comp_monoidHom {M N : Type*} [Monoid M] [Monoid N] {m : ℕ} (φ : M →* N)
    (x : Fin m → M) (j : Fin (m + 1)) :
    Fin.partialProd (⇑φ ∘ x) j = φ (Fin.partialProd x j) := by sorry
