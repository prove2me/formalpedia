-- Prove2me | Theorems.hex_1a.hex_63.Thm_GlobalTheory_UStab_hv
-- name    : GlobalTheory.UStab.hv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:13.975719+00:00
-- url     : https://prove2.me/theorems/1a637e25-f2c7-58c0-8622-0a357258a530
-- title:
--   UStab: hv
-- statement:
--   The UStab construction uses the hv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryConjugateLocal.lean#L109-L111

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA NumberField
open scoped TensorProduct
variable {C : Type} [Ring C] (s : C →+ C) (hm : ∀ x y, s (x * y) = s y * s x) (hi : ∀ x, s (s x) = x)
  (K : Type) [CommRing K]
include hm hi

theorem GlobalTheory.UStab.hv (x : Cˣ) : ((σU (sK s K) (sK_mul s K hm) (sK_sK s K hi) (uK K x) * uK K x : (K ⊗[ℤ] C)ˣ) : K ⊗[ℤ] C)
    = (1 : K) ⊗ₜ (s x * (x : C)) := by sorry
