-- Prove2me | Theorems.hex_09.hex_5b.Thm_GlobalTheory_IntegralDualSlope_dotProduct_mem_one
-- name    : GlobalTheory.IntegralDualSlope.dotProduct_mem_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:44.382853+00:00
-- url     : https://prove2.me/theorems/095b408b-0549-554b-b61e-8ed299438099
-- title:
--   Integral Dual Slope: dot Product mem one
-- statement:
--   The Integral Dual Slope construction uses the dot Product mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianSelfDualMaxSlope.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianSelfDualMaxSlope.lean#L31-L38

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_54.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatHermHermUnitAniso
import Definitions.hex_96.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeCovolumeNonnegStatement
import Definitions.hex_0d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MuMaxNonposOfLcvNonneg
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualFormInvMemSubfield
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvMulVecStarMemDual
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianSelfDualMaxSlope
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
open GlobalTheory GlobalTheory.IntegralDualSlope
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.IntegralDualSlope.dotProduct_mem_one {n : ℕ} {M : Submodule (𝓞 K) (Fin n → K)} {y : Fin n → K}
    (hy : y ∈ coordDual M) : ∀ x ∈ M, y ⬝ᵥ x ∈ (1 : Submodule (𝓞 K) K) := by sorry
