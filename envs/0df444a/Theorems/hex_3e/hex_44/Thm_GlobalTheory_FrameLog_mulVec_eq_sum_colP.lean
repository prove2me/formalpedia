-- Prove2me | Theorems.hex_3e.hex_44.Thm_GlobalTheory_FrameLog_mulVec_eq_sum_colP
-- name    : GlobalTheory.FrameLog.mulVec_eq_sum_colP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:36:21.765981+00:00
-- url     : https://prove2.me/theorems/3e44cde8-8a19-5c30-99ad-623cad72eed7
-- title:
--   Frame Log: mul Vec eq sum col P
-- statement:
--   The Frame Log construction uses the mul Vec eq sum col P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L314-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean#L314-L323

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)

theorem GlobalTheory.FrameLog.mulVec_eq_sum_colP (x : Frame X.Ψ N) (τ : X.Ψ) (v : Fin N → ℂ)
    (hv : ∀ a : Fin N, ¬ (a : ℕ) < X.p0 → v a = 0) :
    mat x τ *ᵥ v = ∑ a : Fin X.p0, v (Fin.castLE X.p0_le a) • X.colP x τ a := by sorry
