-- Prove2me | Theorems.hex_2b.hex_54.Thm_Formalism_MainNotions_Gaps_NetNorms_NetData_Bp_supN
-- name    : Formalism.MainNotions.Gaps.NetNorms.NetData.Bp_supN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:58:53.929145+00:00
-- url     : https://prove2.me/theorems/2b54717d-c285-5c1e-b0f2-a4d3720f529d
-- title:
--   Net Data: Bp sup N
-- statement:
--   The Net Data construction uses the Bp sup N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/NormEuclideanEmbeddingEqNetNorm.lean#L205-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/NormEuclideanEmbeddingEqNetNorm.lean#L205-L205

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_7d.hex_3f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtendedPointBaseChange
import Definitions.hex_fe.hex_e5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NormEuclideanEmbeddingEqNetNorm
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
attribute [instance] NetData.fin
open Formalism.MainNotions.Gaps.NetNorms.NetData
variable (Nt : NetData B j ka)

theorem Formalism.MainNotions.Gaps.NetNorms.NetData.Bp_supN (hM : NetMax Nt) (hL : NetLeSup Nt) : (Nt.Bp hM hL).supN = B.supN := by sorry
