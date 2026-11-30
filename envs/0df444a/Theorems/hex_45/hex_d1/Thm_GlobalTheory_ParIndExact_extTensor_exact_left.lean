-- Prove2me | Theorems.hex_45.hex_d1.Thm_GlobalTheory_ParIndExact_extTensor_exact_left
-- name    : GlobalTheory.ParIndExact.extTensor_exact_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:08:48.921538+00:00
-- url     : https://prove2.me/theorems/45d1a57f-53f7-5660-8afc-fb162acc1862
-- title:
--   Par Ind Exact: ext Tensor exact left
-- statement:
--   The Par Ind Exact construction uses the ext Tensor exact left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L111-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L111-L121

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
open TensorProduct
variable {F G H V₁ V V₂ W : Type} [Field F] [Group G] [Group H]
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V] [Module F V] [AddCommGroup V₂] [Module F V₂]
    [AddCommGroup W] [Module F W]

theorem GlobalTheory.ParIndExact.extTensor_exact_left {ρ₁ : Representation F G V₁} {ρ : Representation F G V}
    {ρ₂ : Representation F G V₂} (B : Representation F H W) (ι : ρ₁.IntertwiningMap ρ)
    (p : ρ.IntertwiningMap ρ₂) (hι : Function.Injective ι) (hp : Function.Surjective p)
    (hpι : ∀ u, p (ι u) = 0) (hex : ∀ v, p v = 0 → ∃ u, ι u = v) :
    ∃ (ι' : (extTensor ρ₁ B).IntertwiningMap (extTensor ρ B)) (p' : (extTensor ρ B).IntertwiningMap (extTensor ρ₂ B)),
      Function.Injective ι' ∧ ∀ x, p' x = 0 → ∃ y, ι' y = x := by sorry
