-- Prove2me | Theorems.hex_25.hex_58.Thm_GlobalTheory_IsoTriv_GaugeBiadd_constantCoeff_vecCons_pair_eq_zero
-- name    : GlobalTheory.IsoTriv.GaugeBiadd.constantCoeff_vecCons_pair_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:24:48.588514+00:00
-- url     : https://prove2.me/theorems/255835b3-2314-532c-948b-f54a9a8f0e9a
-- title:
--   Gauge Biadd: constant Coeff vec Cons pair eq zero
-- statement:
--   The Gauge Biadd construction uses the constant Coeff vec Cons pair eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonGaugeBiadditiveOfLogSumActionLinear.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonGaugeBiadditiveOfLogSumActionLinear.lean#L25-L29

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_05.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinear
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
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.GaugeBiadd
open MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.TB (dAct)
variable {C : Type} [Field C] {d : ℕ} {σ : Type}

theorem GlobalTheory.IsoTriv.GaugeBiadd.constantCoeff_vecCons_pair_eq_zero {τ : Type} {x y : Fin d → MvPowerSeries τ C} (hx : ∀ i, constantCoeff (x i) = 0)
    (hy : ∀ i, constantCoeff (y i) = 0) (j : Fin 2) (i : Fin d) :
    constantCoeff ((![x, y] : Fin 2 → Fin d → MvPowerSeries τ C) j i) = 0 := by sorry
