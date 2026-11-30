-- Prove2me | Theorems.hex_3b.hex_bb.Thm_Formalism_MainNotions_Gaps_NetNorms_sup_L2_bound_of_net
-- name    : Formalism.MainNotions.Gaps.NetNorms.sup_L2_bound_of_net
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:35.502401+00:00
-- url     : https://prove2.me/theorems/3bbbb77f-324b-59d2-a7bc-ea8ae9f3da46
-- title:
--   Net Norms: sup L2 bound of net
-- statement:
--   The Net Norms construction uses the sup L2 bound of net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/InnerEuclideanEmbeddingEqAverage.lean#L50-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/InnerEuclideanEmbeddingEqAverage.lean#L50-L77

import Definitions.hex_fe.hex_e5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NormEuclideanEmbeddingEqNetNorm
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module ComplexConjugate
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.NetNorms
variable {D : D7} {B : WeightFamilies.Prov D} {j : ℕ} {ka : WeightFamilies.Wt D j}

theorem Formalism.MainNotions.Gaps.NetNorms.sup_L2_bound_of_net : SupL2BoundFromNet (D := D) (B := B) (j := j) (ka := ka) := by sorry
