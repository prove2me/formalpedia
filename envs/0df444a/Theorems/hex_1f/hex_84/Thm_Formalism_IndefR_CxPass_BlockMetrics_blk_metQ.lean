-- Prove2me | Theorems.hex_1f.hex_84.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_metQ
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_metQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:35:06.27264+00:00
-- url     : https://prove2.me/theorems/1f846b90-8bc8-5eb0-90d9-56666882990f
-- title:
--   Block Metrics: blk met Q
-- statement:
--   The Block Metrics construction uses the blk met Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L589-L593
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L589-L593

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_metQ {K : Type} [Field K] [NumberField K] {n D : ℕ} (P : Matrix (Fin D) (Fin n) K)
    (H : Matrix (Fin n) (Fin n) K) (XQ : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ) (h : IsQuotMetric P H XQ)
    (v : InfinitePlace K) : metOf (XQ v) = quotMetC (P.map v.embedding) (H.map v.embedding) := by sorry
