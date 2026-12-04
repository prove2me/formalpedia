-- Prove2me | Theorems.hex_33.hex_2a.Thm_GlobalTheory_TypeSum_KCoef_toMK_mem_UJ
-- name    : GlobalTheory.TypeSum.KCoef.toMK_mem_UJ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:15:40.903853+00:00
-- url     : https://prove2.me/theorems/332aa561-073e-5473-b0d7-efb2ac8de3d9
-- title:
--   KCoef: to MK mem UJ
-- statement:
--   The KCoef construction uses the to MK mem UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerKAvgNeZero.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InnerKAvgNeZero.lean#L12-L12

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InnerKAvgNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.KCoef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.KCoef.toMK_mem_UJ (k : KG ε) : toMK k ∈ UJset ε := by sorry
