-- Prove2me | Theorems.hex_13.hex_8e.Thm_GroundTheory_ProfCoh_ideleEmbedding_fst_of_comap_eq
-- name    : GroundTheory.ProfCoh.ideleEmbedding_fst_of_comap_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:31.836014+00:00
-- url     : https://prove2.me/theorems/138e93f1-1bfb-5079-92bb-306be9d068a3
-- title:
--   Prof Coh: idele Embedding fst of comap eq
-- statement:
--   The Prof Coh construction uses the idele Embedding fst of comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Components.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Components.lean#L145-L151

import Mathlib
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition
import Definitions.hex_29.hex_a5.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Components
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
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange FiniteSubfield IdeleLimit SemiLocal GroundTheory.Global.IdeleGroup
open scoped Pointwise NumberField.LiesOver NumberField.AdeleRing
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K F : FiniteSubfield} [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]
variable {v : InfinitePlace K.1} (w : v.placesOver F.1)
omit [Fact (K ≤ F)] [F.1.fixingSubgroup.Normal]

theorem GroundTheory.ProfCoh.ideleEmbedding_fst_of_comap_eq {E : FiniteSubfield} [Algebra F.1 E.1]
    (w' : InfinitePlace E.1) (u : InfinitePlace F.1) (hu : w'.comap (algebraMap F.1 E.1) = u)
    [w'.LiesOver u] (x : IdeleGroup F.1) :
    ((ideleEmbedding F.1 E.1 x : IdeleGroup E.1) : 𝔸[E.1]).1 w' =
      NumberField.LiesOver.completionMap (v := u) (w := w') ((x : 𝔸[F.1]).1 u) := by sorry
