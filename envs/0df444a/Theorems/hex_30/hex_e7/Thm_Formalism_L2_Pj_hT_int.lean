-- Prove2me | Theorems.hex_30.hex_e7.Thm_Formalism_L2_Pj_hT_int
-- name    : Formalism.L2.Pj.hT_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:39:44.472114+00:00
-- url     : https://prove2.me/theorems/30e7a23f-832a-4a8d-a147-d83e8ac466a5
-- title:
--   Pj: h T int
-- statement:
--   The Pj construction uses the h T int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L43-L48

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarHermitianHost

theorem Formalism.L2.Pj.hT_int (D : D7) (j : ℕ) {x y : (D.sp.W j).V} (hx : x ∈ (D.sp.W j).L0) (hy : y ∈ (D.sp.W j).L0) :
    (D.sp.W j).hT x y ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by sorry
