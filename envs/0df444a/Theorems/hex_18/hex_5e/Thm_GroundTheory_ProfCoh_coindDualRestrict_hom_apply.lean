-- Prove2me | Theorems.hex_18.hex_5e.Thm_GroundTheory_ProfCoh_coindDualRestrict_hom_apply
-- name    : GroundTheory.ProfCoh.coindDualRestrict_hom_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:45.183551+00:00
-- url     : https://prove2.me/theorems/185e1ae2-78ff-548f-b740-e50541dcc6bf
-- title:
--   Prof Coh: coind Dual Restrict hom apply
-- statement:
--   The Prof Coh construction uses the coind Dual Restrict hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L111-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L111-L114

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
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
open CategoryTheory MonoidalCategory
universe u
variable {k Γ : Type u} [CommRing k] [Group Γ] (W : Subgroup Γ) (V : Type u) [AddCommGroup V]
  [Module k V]
variable (D : Rep.{u} k Γ)

theorem GroundTheory.ProfCoh.coindDualRestrict_hom_apply
    (l : Rep.coind W.subtype (Rep.trivial k W V) →ₗ[k] D) (a : V) :
    ((coindDualRestrict W V D).hom l : V →ₗ[k] D) a = l ((coindSingle (k := k) W V).hom a) := by sorry
