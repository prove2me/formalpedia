-- Prove2me | Theorems.hex_0f.hex_6f.Thm_GlobalTheory_lcv_nonneg_of_integral_full
-- name    : GlobalTheory.lcv_nonneg_of_integral_full
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:36:02.058331+00:00
-- url     : https://prove2.me/theorems/0f6ff325-6969-5106-ad23-f4e59c1365ce
-- title:
--   Global Theory: lcv nonneg of integral full
-- statement:
--   The Global Theory construction uses the lcv nonneg of integral full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LcvNonnegOfIntegralFull.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LcvNonnegOfIntegralFull.lean#L13-L21

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegLogLeLcvOfIntegralForm
import Definitions.hex_ed.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LcvNonnegOfIntegralFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
open GlobalTheory

theorem GlobalTheory.lcv_nonneg_of_integral_full :
    ∀ (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (j : ℕ) (Γ : Matrix (Fin j) (Fin j) K) (Y : InfinitePlace K → Matrix (Fin j) (Fin j) ℂ) (L : Submodule (𝓞 K) (Fin j → K)), (∀ v, IsUnit (Y v).det) → Submodule.IsLattice K L → Γ.det ≠ 0 → Formalism.HermitianLatticesTheory.IsIntegralLat (R := 𝓞 K) (hform Γ) L → (∏ v : InfinitePlace K, ‖v.embedding Γ.det‖ ≤ ∏ v : InfinitePlace K, (gram Y v (fun i => (Pi.single i 1 : Fin j → K))).det.re) → 0 ≤ lcv Y L := by sorry
