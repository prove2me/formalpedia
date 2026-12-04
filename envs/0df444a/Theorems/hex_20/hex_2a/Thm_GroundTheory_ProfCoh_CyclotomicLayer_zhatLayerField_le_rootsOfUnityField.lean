-- Prove2me | Theorems.hex_20.hex_2a.Thm_GroundTheory_ProfCoh_CyclotomicLayer_zhatLayerField_le_rootsOfUnityField
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.zhatLayerField_le_rootsOfUnityField
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:38.001174+00:00
-- url     : https://prove2.me/theorems/202a2d5e-2af3-5675-94b7-9f45b1f6b45d
-- title:
--   Cyclotomic Layer: zhat Layer Field le roots Of Unity Field
-- statement:
--   The Cyclotomic Layer construction uses the zhat Layer Field le roots Of Unity Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BrauerSplitLayers.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BrauerSplitLayers.lean#L36-L43

import Mathlib
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
import Definitions.hex_a9.hex_11.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BrauerSplitLayers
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
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer

theorem GroundTheory.ProfCoh.CyclotomicLayer.zhatLayerField_le_rootsOfUnityField (q : Nat.Primes) (a : ℕ) :
    zhatLayerField (primePowPNat (q : ℕ) a) ≤ rootsOfUnityField ((q : ℕ) ^ (a + unitsLevel (q : ℕ))) := by sorry
