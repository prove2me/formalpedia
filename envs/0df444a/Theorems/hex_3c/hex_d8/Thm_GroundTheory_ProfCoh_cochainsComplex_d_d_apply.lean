-- Prove2me | Theorems.hex_3c.hex_d8.Thm_GroundTheory_ProfCoh_cochainsComplex_d_d_apply
-- name    : GroundTheory.ProfCoh.cochainsComplex_d_d_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:32:59.239771+00:00
-- url     : https://prove2.me/theorems/3cd8dbd2-5c6d-40d7-8ca2-19a5958a61fb
-- title:
--   Prof Coh: cochains Complex d d apply
-- statement:
--   The Prof Coh construction uses the cochains Complex d d apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L154-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L154-L158

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal]
variable {A N} {x : N → A} {y : G → A}

theorem GroundTheory.ProfCoh.cochainsComplex_d_d_apply {B : Rep.{u} k G} [IsDiscreteRep B] (i j l : ℕ)
    (v : (cochainsComplex B).X i) :
    ((cochainsComplex B).d j l).hom (((cochainsComplex B).d i j).hom v) = 0 := by sorry
