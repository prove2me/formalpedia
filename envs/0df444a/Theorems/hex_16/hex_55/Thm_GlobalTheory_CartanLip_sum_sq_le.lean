-- Prove2me | Theorems.hex_16.hex_55.Thm_GlobalTheory_CartanLip_sum_sq_le
-- name    : GlobalTheory.CartanLip.sum_sq_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:49:47.859082+00:00
-- url     : https://prove2.me/theorems/165501f5-2a2a-54d3-baac-f55d2b97332d
-- title:
--   Cartan Lip: sum sq le
-- statement:
--   The Cartan Lip construction uses the sum sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumNormSqExpHermSubOneLeBlockMat.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumNormSqExpHermSubOneLeBlockMat.lean#L52-L61

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_be.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormSqExpHermSubOneLeBlockMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanLip
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CartanLip.sum_sq_le (H H' : Matrix n n ℂ) (hH : Hᴴ = H) (hH' : H'ᴴ = H') :
    ∑ a, ∑ b, ‖(NormedSpace.exp (-(Complex.I • H')) * NormedSpace.exp (Complex.I • H) - 1) a b‖ ^ 2 ≤
      ∑ a, ∑ b, ‖(H - H') a b‖ ^ 2 := by sorry
