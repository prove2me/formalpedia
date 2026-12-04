-- Prove2me | solution 1 for GlobalTheory.ColNorms.SumBound.ipAt_self_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:59:18.250484+00:00
-- url     : https://prove2.me/submissions/dfc39903-1683-464c-acae-cd37235a00d3

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAtInvNatSmulSelf
import Theorems.hex_f8.hex_ea.Thm_GlobalTheory_ColNorms_SumBound_pairAt_self_nonneg
import Theorems.hex_99.hex_78.Thm_GlobalTheory_ColNorms_SumBound_ipAt_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.SumBound
open NumberField IsDedekindDomain
open Formalism.L2.DIV Formalism.L2.Col GlobalTheory.ColNorms
open scoped ComplexOrder Matrix
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (v : InfinitePlace K)
namespace GlobalTheory.ColNorms.SumBound
theorem _root_.solution (h : S.Ok) (hp : PosAt S v) (φ : S.D → S.V) : 0 ≤ (S.ipAt h v φ φ).re := by
  rw [ipAt_re]
  exact Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (pairAt_self_nonneg S v hp _)
end GlobalTheory.ColNorms.SumBound
