-- Prove2me | Theorems.hex_37.hex_1b.Thm_GlobalTheory_ParIndExact_subQuot_exact
-- name    : GlobalTheory.ParIndExact.subQuot_exact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:05:20.581275+00:00
-- url     : https://prove2.me/theorems/371b7dae-5040-5c84-80de-84cf5063dee1
-- title:
--   Par Ind Exact: sub Quot exact
-- statement:
--   The Par Ind Exact construction uses the sub Quot exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L49-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIrreducibleSubquotientTwoBlockConstituents.lean#L49-L80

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
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V] {ρ : Representation F G V}

theorem GlobalTheory.ParIndExact.subQuot_exact {S U T : Subrepresentation ρ} (hTU : T ≤ U) (hUS : U ≤ S) :
    ∃ (ι : (subQuot U T).IntertwiningMap (subQuot S T)) (p : (subQuot S T).IntertwiningMap (subQuot S U)),
      Function.Injective ι ∧ Function.Surjective p ∧ (∀ y, p (ι y) = 0) ∧ ∀ x, p x = 0 → ∃ y, ι y = x := by sorry
