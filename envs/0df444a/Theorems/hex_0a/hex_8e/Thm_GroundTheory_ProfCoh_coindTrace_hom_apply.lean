-- Prove2me | Theorems.hex_0a.hex_8e.Thm_GroundTheory_ProfCoh_coindTrace_hom_apply
-- name    : GroundTheory.ProfCoh.coindTrace_hom_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:37.08637+00:00
-- url     : https://prove2.me/theorems/0a8ef59a-af5d-5e83-80f1-7018bbd3ef31
-- title:
--   Prof Coh: coind Trace hom apply
-- statement:
--   The Prof Coh construction uses the coind Trace hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ShapiroDefs.lean#L90-L92

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_25.hex_f6.Def_GroundTheory_ProfiniteCohomology_CoinducedModules
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Topology
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable (U : Subgroup G)
variable (A : Rep.{u} k G)
variable [U.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

theorem GroundTheory.ProfCoh.coindTrace_hom_apply (f : Rep.coind U.subtype (Rep.res U.subtype A)) :
    (coindTrace U A).hom f = ∑ c : G ⧸ U, coindTraceTerm U A c f := by sorry
