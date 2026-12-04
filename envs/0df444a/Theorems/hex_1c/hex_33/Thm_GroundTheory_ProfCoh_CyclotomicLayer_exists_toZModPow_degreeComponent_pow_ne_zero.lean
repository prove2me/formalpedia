-- Prove2me | Theorems.hex_1c.hex_33.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_toZModPow_degreeComponent_pow_ne_zero
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.exists_toZModPow_degreeComponent_pow_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:10.971928+00:00
-- url     : https://prove2.me/theorems/1c335f25-0d4f-5243-81f7-5b6b490812e8
-- title:
--   Cyclotomic Layer: exists to ZMod Pow degree Component pow ne zero
-- statement:
--   The Cyclotomic Layer construction uses the exists to ZMod Pow degree Component pow ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L67-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L67-L84

import Mathlib
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer

theorem GroundTheory.ProfCoh.CyclotomicLayer.exists_toZModPow_degreeComponent_pow_ne_zero (q : Nat.Primes) (p : ℕ) [Fact p.Prime]
    {c : ℕ} (hc : c ≠ 0) :
    ∃ n, ∀ (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})],
      ∃ σ ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P,
        PadicInt.toZModPow n (Multiplicative.toAdd (degreeComponent q (σ ^ c))) ≠ 0 := by sorry
