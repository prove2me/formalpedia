-- Prove2me | Theorems.hex_03.hex_20.Thm_Formalism_L2_Pj_int_exists_smul_mem_latW
-- name    : Formalism.L2.Pj.int_exists_smul_mem_latW
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:51:37.69029+00:00
-- url     : https://prove2.me/theorems/03200f3e-50d8-56f1-a806-a457e9716df7
-- title:
--   Pj: int exists smul mem lat W
-- statement:
--   The Pj construction uses the int exists smul mem lat W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L257-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L257-L263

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
attribute [local instance] Formalism.L2.Pj.instStarModuleHost

theorem Formalism.L2.Pj.int_exists_smul_mem_latW (hP : Formalism.BasicNotions.FactPrincipalDatum) (D : D7) (j : ℕ) (v : (D.sp.W j).V) :
    ∃ s ∈ nonZeroDivisors (𝓞 D.host.E), s • v ∈ latW D j := by sorry
