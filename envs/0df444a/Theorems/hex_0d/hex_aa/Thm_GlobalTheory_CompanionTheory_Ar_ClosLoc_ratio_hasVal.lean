-- Prove2me | Theorems.hex_0d.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_ClosLoc_ratio_hasVal
-- name    : GlobalTheory.CompanionTheory.Ar.ClosLoc.ratio_hasVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:34:55.008237+00:00
-- url     : https://prove2.me/theorems/0daae5f4-6b3f-52d0-86b0-81ce76ef358d
-- title:
--   Clos Loc: ratio has Val
-- statement:
--   The Clos Loc construction uses the ratio has Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringCoordRatioValue.lean#L105-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringCoordRatioValue.lean#L105-L119

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
import Definitions.hex_e6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneMemChartLatNm
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringCoordRatioValue
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClosLoc
open GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {L : Type} [Field L] {z : (Σ k, ι k) → L}

theorem GlobalTheory.CompanionTheory.Ar.ClosLoc.ratio_hasVal (hz : z ∈ ptsOver L (mCoordIdeal y)) (k : K) (a b : ι k) (hb : z ⟨k, b⟩ ≠ 0) :
    y ⟨k, b⟩ ≠ 0 ∧ HasVal y (0 : K → ℤ) (y ⟨k, a⟩ / y ⟨k, b⟩) z (z ⟨k, a⟩ / z ⟨k, b⟩) := by sorry
