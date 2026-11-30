-- Prove2me | Theorems.hex_13.hex_ee.Thm_GlobalTheory_Mem_WildChar_orders_on_units
-- name    : GlobalTheory.Mem.WildChar.orders_on_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:59:01.83348+00:00
-- url     : https://prove2.me/theorems/13eeb410-2252-4be9-b542-ed4464463fe6
-- title:
--   Wild Char: orders on units
-- statement:
--   The Wild Char construction uses the orders on units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedPowSubOneLtOne.lean#L150-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedPowSubOneLtOne.lean#L150-L180

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_9c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLe
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host IsLocalRing Polynomial
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WildChar
variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

theorem GlobalTheory.Mem.WildChar.orders_on_units : ∀ (L : Type) [Field L] [NumberField L] (χ : HChar L) (v : HeightOneSpectrum (𝓞 L)), (χ.TameAt v → ∀ x, IsUnitAt v x → χ.loc v x ^ (Ideal.absNorm v.asIdeal - 1) = 1) ∧ ((∀ x : (v.adicCompletion L)ˣ, x ^ (Ideal.absNorm v.asIdeal - 1) = 1 → χ.loc v x = 1) → ∀ x, IsUnitAt v x → ∃ n : ℕ, χ.loc v x ^ (Ideal.absNorm v.asIdeal ^ n) = 1) := by sorry
