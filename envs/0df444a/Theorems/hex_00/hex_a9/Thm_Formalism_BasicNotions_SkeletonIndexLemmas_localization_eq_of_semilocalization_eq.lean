-- Prove2me | Theorems.hex_00.hex_a9.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_localization_eq_of_semilocalization_eq
-- name    : Formalism.BasicNotions.SkeletonIndexLemmas.localization_eq_of_semilocalization_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:23:58.143976+00:00
-- url     : https://prove2.me/theorems/00a94549-14f5-5adf-bccb-0cf93f97afa6
-- title:
--   Skeleton Index Lemmas: localization eq of semilocalization eq
-- statement:
--   The Skeleton Index Lemmas construction uses the localization eq of semilocalization eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L527-L535
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L527-L535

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem Formalism.BasicNotions.SkeletonIndexLemmas.localization_eq_of_semilocalization_eq (w : HeightOneSpectrum (𝓞 K)) {X Y : Submodule (𝓞 K) V}
    (h : loc (K := K) w.asIdeal X = loc (K := K) w.asIdeal Y) : localization₂ w.asIdeal X = localization₂ w.asIdeal Y := by sorry
