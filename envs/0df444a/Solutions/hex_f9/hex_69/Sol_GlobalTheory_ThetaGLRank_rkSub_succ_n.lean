-- Prove2me | solution 1 for GlobalTheory.ThetaGLRank.rkSub_succ_n
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:48:17.525382+00:00
-- url     : https://prove2.me/submissions/432ec053-b306-48bf-a99e-e2067def949c

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub
open GlobalTheory GlobalTheory.ThetaGLRank
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
theorem solution : rkSub k n m (n + 1) = ⊥ := by
  refine eq_bot_iff.2 fun Φ h => ?_
  refine funext fun x => h.2 x ?_
  have : x.rank ≤ n := by simpa using Matrix.rank_le_height x
  omega
