-- Prove2me | Theorems.hex_24.hex_25.Thm_GlobalTheory_DualInt_inv_mulVec_star_mem_dual
-- name    : GlobalTheory.DualInt.inv_mulVec_star_mem_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:54:16.506044+00:00
-- url     : https://prove2.me/theorems/2425b99c-7ca3-46d0-9181-a71cf8a6da8e
-- title:
--   Dual Int: inv mul Vec star mem dual
-- statement:
--   The Dual Int construction uses the inv mul Vec star mem dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InvMulVecStarMemDual.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InvMulVecStarMemDual.lean#L26-L37

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvMulVecStarMemDual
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
open GlobalTheory GlobalTheory.DualInt

theorem GlobalTheory.DualInt.inv_mulVec_star_mem_dual {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) K) (hH : IsUnit H.det) (M : Submodule (𝓞 K) (Fin n → K))
    (y : Fin n → K) (hy : ∀ x ∈ M, y ⬝ᵥ x ∈ (1 : Submodule (𝓞 K) K)) :
    H⁻¹ *ᵥ star y ∈ Formalism.HermitianLatticesTheory.dual (hform H) M := by sorry
