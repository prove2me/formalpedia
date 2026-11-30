-- Prove2me | Theorems.hex_3e.hex_97.Thm_GlobalTheory_SW_TensLat_tens_eq_of_pseudoBasis
-- name    : GlobalTheory.SW.TensLat.tens_eq_of_pseudoBasis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:46:52.810198+00:00
-- url     : https://prove2.me/theorems/3e97aa70-858b-5278-b7fb-9fb41bdd3599
-- title:
--   Tens Lat: tens eq of pseudo Basis
-- statement:
--   The Tens Lat construction uses the tens eq of pseudo Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/TensorLatticeSelfDualSemicharacterIndex.lean#L114-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/TensorLatticeSelfDualSemicharacterIndex.lean#L114-L145

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_21.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_HermitianLattices_TraceFormBilinSeparatingLeftIff
import Definitions.hex_04.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocalizedModuleSubtype
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical nonZeroDivisors
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensLat
noncomputable section
variable {E : Type} [Field E] [NumberField E] {n r : ℕ}

theorem GlobalTheory.SW.TensLat.tens_eq_of_pseudoBasis {A : Lt E n} (e : Module.Basis (Fin n) E (Fin n → E))
    (c : Fin n → FractionalIdeal (𝓞 E)⁰ E) (hc : ∀ a, c a ≠ 0)
    (hA : ∀ v, v ∈ A ↔ ∀ a, e.repr v a ∈ c a) (B : Lt E r) :
    tens A B = (AddSubgroup.pi Set.univ fun a => fracMul (c a) B).comap (colCoord e) := by sorry
