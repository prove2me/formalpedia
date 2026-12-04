-- Prove2me | Theorems.hex_30.hex_f6.Thm_GlobalTheory_EX_WinLow_place_data
-- name    : GlobalTheory.EX.WinLow.place_data
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:03.145462+00:00
-- url     : https://prove2.me/theorems/30f61f28-5e0f-5a54-9133-9fc1d40cf214
-- title:
--   Win Low: place data
-- statement:
--   The Win Low construction uses the place data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DimVRowPos.lean#L248-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DimVRowPos.lean#L248-L321

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_c6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostBoundsTwoMulRpowLogSqLe
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTopCountLeConstMulLog
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DimVRowPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.WinLow
open Formalism.MainNotions.StandardLattice Finset

theorem GlobalTheory.EX.WinLow.place_data {R : Ranks} (p : HCParam R) (x Δ a B h0 b1 : ℝ) (hx : 1 ≤ x) (hΔ : 1 ≤ Δ) (hh : 0 ≤ h0)
    (hv : ∀ i : Fin (R.k - 1), ((p.v i : ℚ) : ℝ) = ((R.k - 2 - i.1 : ℕ) : ℝ) * (4 * Δ))
    (hu : ∀ (h : 0 < R.k) (h' : R.k - 1 < R.k),
      (((p.u ⟨0, h⟩ : ℚ) : ℝ) ≤ 2 * a ∧ -a ≤ ((p.u ⟨R.k - 1, h'⟩ : ℚ) : ℝ)) ∨
      (((p.u ⟨0, h⟩ : ℚ) : ℝ) = ((R.k - 2 : ℕ) : ℝ) * (4 * Δ) + R.k * (4 * Δ) + 1 / 2 ∧
        ((p.u ⟨R.k - 1, h'⟩ : ℚ) : ℝ) = -1 / 2))
    (hb : ∀ j : Fin R.m, ((p.b j : ℚ) : ℝ) = b1 + j.1 * h0 ∧ ((p.e j : ℚ) : ℝ) = ((p.b j : ℚ) : ℝ) + h0 / 2)
    (hlo : x * (R.k * (4 * Δ) + h0) ≤ b1) (hup : b1 + R.m * h0 ≤ 2 * B) :
    Formalism.LogVandermondeBounds.StandardLattice.PlaceData x Δ a B R.k R.m (seqOf p.u) (seqOf p.v) (seqOf p.b) (seqOf p.e) ∧
      ∀ j < R.m, 1 ≤ seqOf p.e j := by sorry
