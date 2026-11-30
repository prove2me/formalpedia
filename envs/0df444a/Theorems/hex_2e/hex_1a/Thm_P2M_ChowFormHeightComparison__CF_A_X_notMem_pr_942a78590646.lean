-- Prove2me | Theorems.hex_2e.hex_1a.Thm_P2M_ChowFormHeightComparison__CF_A_X_notMem_pr_942a78590646
-- name    : P2M_ChowFormHeightComparison__CF_A_X_notMem_pr_942a78590646
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:52:11.78056+00:00
-- url     : https://prove2.me/theorems/2e1a55ee-f69c-5e5b-8380-5815e528f957
-- title:
--   P2 M Chow Form Height Comparison  CF A X not Mem pr 942a78590646: P2 M Chow Form Height Comparison  CF A X not Mem pr 942a78590646
-- statement:
--   The P2 M Chow Form Height Comparison  CF A X not Mem pr 942a78590646 construction uses the P2 M Chow Form Height Comparison  CF A X not Mem pr 942a78590646 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L75-L77

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}

theorem P2M_ChowFormHeightComparison__CF_A_X_notMem_pr_942a78590646 (hk : t k = 1) (q : Ideal A) [hq : q.IsPrime] : X k ∉ pr c t q := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«X_notMem_pr» := P2M_ChowFormHeightComparison__CF_A_X_notMem_pr_942a78590646
