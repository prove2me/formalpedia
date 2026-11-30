-- Prove2me | Theorems.hex_3f.hex_bd.Thm_GlobalTheory_MainTermWeight_wtNonneg_rename
-- name    : GlobalTheory.MainTermWeight.wtNonneg_rename
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:41:45.091142+00:00
-- url     : https://prove2.me/theorems/3fbde0fc-0c03-5831-8ed1-06f90584c346
-- title:
--   Main Term Weight: wt Nonneg rename
-- statement:
--   The Main Term Weight construction uses the wt Nonneg rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/WeightGaugeSubMainTermLeaf.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/WeightGaugeSubMainTermLeaf.lean#L21-L36

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_fe.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FactorizationLeFourFifteenths
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightSubstNonneg
import Definitions.hex_16.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffLeafGaugeSubMainTermEqZeroOnFirstAxisStatement
import Definitions.hex_d1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivLeafGaugeEqPairingAddIntegralStatement
import Definitions.hex_25.hex_32.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HPullWUpGTwoGroupEmbeddingEqRenameStatement
import Definitions.hex_a8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LinearSubstCoordinateWeightNonnegRadiusStatement
import Definitions.hex_e6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightGaugeSubMainTermLeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
open GlobalTheory GlobalTheory.MainTermWeight
open GlobalTheory.WeightSubst
variable {C : Type} [Field C]

theorem GlobalTheory.MainTermWeight.wtNonneg_rename (v : AddValuation C (WithTop ℝ)) {σ τ : Type} [Finite σ] (f : σ ↪ τ) (ρ : τ → ℝ)
    (r : ℝ) (hr : ∀ s, ρ (f s) = r) (F : MvPowerSeries σ C)
    (hF : ∀ μ : σ →₀ ℕ, ((-((μ.degree : ℝ) * r) : ℝ) : WithTop ℝ) ≤ v (MvPowerSeries.coeff μ F)) :
    WtNonneg v ρ (MvPowerSeries.rename f F) := by sorry
