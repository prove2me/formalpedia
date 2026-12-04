-- Prove2me | Theorems.hex_34.hex_3b.Thm_Formalism_L2_SG_Pf_RowForm_ClassFrameOperators_conjL_hsEmb
-- name    : Formalism.L2.SG.Pf.RowForm.ClassFrameOperators.conjL_hsEmb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:05:07.630994+00:00
-- url     : https://prove2.me/theorems/343b8bcf-d354-5dc3-b6a1-ed42759024e8
-- title:
--   Class Frame Operators: conj L hs Emb
-- statement:
--   The Class Frame Operators construction uses the conj L hs Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrame.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/ClassFrame.lean#L97-L101

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_d4.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_ClassFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm Formalism.L2.SG.Pf.RowForm.ClassFrameOperators
open Formalism.L2.SG.PackageTie
variable {Wq Wp : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem Formalism.L2.SG.Pf.RowForm.ClassFrameOperators.conjL_hsEmb (U : Wp ≃ₗᵢ[ℂ] Wp) (U' : Wq ≃ₗᵢ[ℂ] Wq) (A : Wq →L[ℂ] Wp) :
    conjL U U' (hsEmb A) = hsEmb ((U : Wp →L[ℂ] Wp).comp (A.comp (U'.symm : Wq →L[ℂ] Wq))) := by sorry
