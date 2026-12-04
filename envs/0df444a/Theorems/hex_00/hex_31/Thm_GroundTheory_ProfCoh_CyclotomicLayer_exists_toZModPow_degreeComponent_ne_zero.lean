-- Prove2me | Theorems.hex_00.hex_31.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_toZModPow_degreeComponent_ne_zero
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.exists_toZModPow_degreeComponent_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:07.221145+00:00
-- url     : https://prove2.me/theorems/0031d176-3d3a-55e4-84ea-b2114ffbd474
-- title:
--   Cyclotomic Layer: exists to ZMod Pow degree Component ne zero
-- statement:
--   The Cyclotomic Layer construction uses the exists to ZMod Pow degree Component ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L20-L36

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

theorem GroundTheory.ProfCoh.CyclotomicLayer.exists_toZModPow_degreeComponent_ne_zero (q : Nat.Primes) (w : ℤ_[q]ˣ)
    (hw : padicUnitsLog q w ≠ 1) :
    ∃ n, ∀ σ : Gal(ℚ̄/ℚ),
      (modCharacter ((q : ℕ) ^ (n + unitsLevel q)) σ : ZMod ((q : ℕ) ^ (n + unitsLevel q))) =
        PadicInt.toZModPow (n + unitsLevel q) (w : ℤ_[q]) →
      PadicInt.toZModPow n (Multiplicative.toAdd (degreeComponent q σ)) ≠ 0 := by sorry
