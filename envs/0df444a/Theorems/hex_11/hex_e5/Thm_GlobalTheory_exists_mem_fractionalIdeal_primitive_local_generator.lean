-- Prove2me | Theorems.hex_11.hex_e5.Thm_GlobalTheory_exists_mem_fractionalIdeal_primitive_local_generator
-- name    : GlobalTheory.exists_mem_fractionalIdeal_primitive_local_generator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:55.627988+00:00
-- url     : https://prove2.me/theorems/11e5d30b-c4e2-4577-ab26-4f3677cecb1f
-- title:
--   Global Theory: exists mem fractional Ideal primitive local generator
-- statement:
--   The Global Theory construction uses the exists mem fractional Ideal primitive local generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealPrimitiveLocalGeneratorA.lean#L150-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealPrimitiveLocalGeneratorA.lean#L150-L223

import Mathlib
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsSat
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealGeneratorAtPrimesOverStatement
import Definitions.hex_7c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularLiftOfUnimodularMod
import Definitions.hex_28.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealPrimitiveLocalGeneratorA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
open Formalism.L2.SG.Pf.LatEx

theorem GlobalTheory.exists_mem_fractionalIdeal_primitive_local_generator : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Module.finrank F E = 2 → ∀ (c : FractionalIdeal (nonZeroDivisors (𝓞 E)) E), c ≠ 0 → ∀ N : 𝓞 E, N ≠ 0 → ∃ a : E, a ∈ c ∧ (∀ Q : Ideal (𝓞 E), Q.IsMaximal → N ∈ Q → a ∉ (Q : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * c) ∧ ∀ p : Ideal (𝓞 F), p.IsMaximal → a ∉ ((Ideal.map (algebraMap (𝓞 F) (𝓞 E)) p : Ideal (𝓞 E)) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * c := by sorry
