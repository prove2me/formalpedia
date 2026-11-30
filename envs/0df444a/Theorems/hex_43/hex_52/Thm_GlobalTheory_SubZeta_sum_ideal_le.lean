-- Prove2me | Theorems.hex_43.hex_52.Thm_GlobalTheory_SubZeta_sum_ideal_le
-- name    : GlobalTheory.SubZeta.sum_ideal_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:07:06.558949+00:00
-- url     : https://prove2.me/theorems/435220b2-2825-4eff-9bbd-17cc54ff0922
-- title:
--   Sub Zeta: sum ideal le
-- statement:
--   The Sub Zeta construction uses the sum ideal le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L56-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumSublatticeIndexRpowLeSolomon.lean#L56-L85

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.SubZeta.sum_ideal_le [Finite (IsLocalRing.ResidueField O)] (σ : ℝ) (hσ : 0 < σ) (D : Finset (Ideal O))
    (hD : ∀ I ∈ D, I.toAddSubgroup.index ≠ 0) :
    ∑ I ∈ D, (I.toAddSubgroup.index : ℝ) ^ (-σ) ≤
      (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ (-σ))⁻¹ := by sorry
