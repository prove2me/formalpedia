-- Prove2me | Theorems.hex_24.hex_a1.Thm_GlobalTheory_CMModel_mem_adjoin_of_invariant
-- name    : GlobalTheory.CMModel.mem_adjoin_of_invariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:06:26.566689+00:00
-- url     : https://prove2.me/theorems/24a16afa-7566-5868-9312-fad6fd8d8313
-- title:
--   CMModel: mem adjoin of invariant
-- statement:
--   The CMModel construction uses the mem adjoin of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegersLatticeInvariantsNeZero.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegersLatticeInvariantsNeZero.lean#L56-L62

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_8c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersLatticeInvariantsNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Published Formalism.L2.Th1.F
open scoped IntermediateField
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.mem_adjoin_of_invariant {p : ℕ} {L : PeriodPair} (hL : IsIntegersLattice p L) (m : ℂ) (hm0 : m ≠ 0)
    (e2 : (m ^ 4)⁻¹ * L.g₂ = L.g₂) (e3 : (m ^ 6)⁻¹ * L.g₃ = L.g₃) : m ∈ ℚ⟮sqrtNegNat p⟯ := by sorry
