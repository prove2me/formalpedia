-- Prove2me | Theorems.hex_03.hex_4a.Thm_GlobalTheory_exists_isSymplecticBasis_of_finrank
-- name    : GlobalTheory.exists_isSymplecticBasis_of_finrank
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T11:10:40.291083+00:00
-- url     : https://prove2.me/theorems/034addde-fb69-4023-9cd5-fe02b3baee42
-- title:
--   Global Theory: exists is Symplectic Basis of finrank
-- statement:
--   The Global Theory construction uses the exists is Symplectic Basis of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/DualRestrictSurjectiveOfIsTorsionFreeQuotient.lean#L466-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/DualRestrictSurjectiveOfIsTorsionFreeQuotient.lean#L466-L471

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Function
open GlobalTheory
variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M]
  [Module R M] [Module.Free R M] [Module.Finite R M] {B : LinearMap.BilinForm R M}

theorem GlobalTheory.exists_isSymplecticBasis_of_finrank (hB : B.IsAlt) (hp : Bijective B) {g : ℕ}
    (hg : finrank R M = 2 * g) : ∃ b : Basis (Fin g ⊕ Fin g) R M, IsSymplecticBasis B b := by sorry
