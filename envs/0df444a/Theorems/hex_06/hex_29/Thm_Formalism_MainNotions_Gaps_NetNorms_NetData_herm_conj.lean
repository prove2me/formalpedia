-- Prove2me | Theorems.hex_06.hex_29.Thm_Formalism_MainNotions_Gaps_NetNorms_NetData_herm_conj
-- name    : Formalism.MainNotions.Gaps.NetNorms.NetData.herm_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:02:18.684685+00:00
-- url     : https://prove2.me/theorems/06290991-c291-57c6-bd92-6a86580b3f76
-- title:
--   Net Data: herm conj
-- statement:
--   The Net Data construction uses the herm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/InnerEuclideanEmbeddingEqAverage.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/InnerEuclideanEmbeddingEqAverage.lean#L42-L46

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
open Formalism.MainNotions.Gaps.NetNorms.NetData
variable (Nt : NetData B j ka)

theorem Formalism.MainNotions.Gaps.NetNorms.NetData.herm_conj : Nt.herm.Conj := by sorry
