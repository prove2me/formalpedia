-- Prove2me | Theorems.hex_39.hex_79.Thm_Formalism_L2_SG_Pf_TupGlobApprox_cOf_sub_one
-- name    : Formalism.L2.SG.Pf.TupGlobApprox.cOf_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:25:51.3104+00:00
-- url     : https://prove2.me/theorems/39794cd3-8e60-560d-be21-a1cb8e6091b6
-- title:
--   Tup Glob Approx: c Of sub one
-- statement:
--   The Tup Glob Approx construction uses the c Of sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CloseOfTarget.lean#L146-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CloseOfTarget.lean#L146-L161

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {K : Type*} [CommRing K] {I : Subring K} {n : ℕ}

theorem Formalism.L2.SG.Pf.TupGlobApprox.cOf_sub_one {σ : Fin n → Fin n} (hσ : ∀ a, σ (σ a) = a) {ν : Fin n → K} (hν : ∀ a, IsUnit (ν a))
    {t c : K} (hb : ∀ a, t * ν a ∈ I) (hb' : ∀ a, t * Ring.inverse (ν a) ∈ I) {z : Matrix (Fin n) (Fin n) K}
    (hz : EntIn (lat I (t * (t * c))) (z - 1)) : EntIn (lat I c) (cOf σ ν z - 1) := by sorry
