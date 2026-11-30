-- Prove2me | Theorems.hex_27.hex_60.Thm_GlobalTheory_InertiaLift_exists_mem_Ine_eq_on
-- name    : GlobalTheory.InertiaLift.exists_mem_Ine_eq_on
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:44.1028+00:00
-- url     : https://prove2.me/theorems/27606a5d-5151-4705-b267-45cd1139b109
-- title:
--   Inertia Lift: exists mem Ine eq on
-- statement:
--   The Inertia Lift construction uses the exists mem Ine eq on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaLiftOfResidualTrivial.lean#L8-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertiaLiftOfResidualTrivial.lean#L8-L66

import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_4d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaLiftOfResidualTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne Pointwise
open GlobalTheory GlobalTheory.InertiaLift

theorem GlobalTheory.InertiaLift.exists_mem_Ine_eq_on : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)), IsPlaceOver A w →
    ∀ (L : IntermediateField E Ω) (ψ : G E Ω), ψ ∈ Dec (F := E) A →
    (∀ x ∈ L, IsIntegral ℤ x → A.valuation (ψ x - x) < 1) →
    ∃ ι ∈ Ine (F := E) A, ∀ x ∈ L, ι x = ψ x := by sorry
