-- Prove2me | Theorems.hex_0e.hex_71.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_lidx_map
-- name    : Formalism.BasicNotions.SkeletonIndexLemmas.lidx_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:41.115893+00:00
-- url     : https://prove2.me/theorems/0e710996-a9f3-5efd-ba73-e82ff6b6cee9
-- title:
--   Skeleton Index Lemmas: lidx map
-- statement:
--   The Skeleton Index Lemmas construction uses the lidx map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L358-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L358-L362

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.SkeletonIndexLemmas
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
open scoped Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']

theorem Formalism.BasicNotions.SkeletonIndexLemmas.lidx_map (w : HeightOneSpectrum (𝓞 K)) (f : V →ₗ[K] V') (hf : Function.Injective f)
    (A B : Submodule (𝓞 K) V) :
    lidx w.asIdeal (A.map (f.restrictScalars (𝓞 K))) (B.map (f.restrictScalars (𝓞 K))) = lidx w.asIdeal A B := by sorry
