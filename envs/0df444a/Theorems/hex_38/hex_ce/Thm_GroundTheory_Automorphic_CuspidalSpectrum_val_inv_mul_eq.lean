-- Prove2me | Theorems.hex_38.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_val_inv_mul_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.val_inv_mul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:07.561041+00:00
-- url     : https://prove2.me/theorems/38ced36b-4a8f-53c5-be57-2af6d367df09
-- title:
--   Cuspidal Spectrum: val inv mul eq
-- statement:
--   The Cuspidal Spectrum construction uses the val inv mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L133-L139

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure] {β : ArchMatrix K n → ℝ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.val_inv_mul_eq {k : ℕ} {Y : Fin k → ArchMatrix K n} (hY : ∀ i j, Y i * Y j = 0)
    {C : ArchUnits K n} {ε : Fin k → Bool} (hC : (C : ArchMatrix K n) = 1 + altPoint Y ε)
    (A : ArchUnits K n) :
    ((C⁻¹ * A : ArchUnits K n) : ArchMatrix K n) =
      (A : ArchMatrix K n) + altPoint (fun i => -(Y i * (A : ArchMatrix K n))) ε := by sorry
