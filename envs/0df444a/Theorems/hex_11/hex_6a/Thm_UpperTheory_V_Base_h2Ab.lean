-- Prove2me | Theorems.hex_11.hex_6a.Thm_UpperTheory_V_Base_h2Ab
-- name    : UpperTheory.V.Base.h2Ab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:35.783165+00:00
-- url     : https://prove2.me/theorems/116a0d01-8878-4882-b8a5-2b521d338fc8
-- title:
--   Base: h2 Ab
-- statement:
--   The Base construction uses the h2 Ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/LengthSpanCocycleFinite.lean#L28-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/LengthSpanCocycleFinite.lean#L28-L118

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_a7.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenCokerLe
import Definitions.hex_db.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LengthSpanCocycleFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal UpperTheory.V.Base

theorem UpperTheory.V.Base.h2Ab :
    ∀ (R Q N : Type) [CommRing R] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q] [AddCommGroup N] [Module R N]
      [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousConstSMul R N] [DiscreteTopology N] [IsPrincipalIdealRing R] [Group Q] (σ : Representation R Q N), (∀ a b : Q, a * b = b * a) → (∀ m : N, Module.length R (Submodule.span R {m}) ≠ ⊤) →
      (∀ g, ∃ c : R, ∀ m, σ g m = c • m) → Module.length R (H2 σ) ≤ (Nat.card Q : ℕ∞) ^ 2 * Module.length R (H0 σ) := by sorry
