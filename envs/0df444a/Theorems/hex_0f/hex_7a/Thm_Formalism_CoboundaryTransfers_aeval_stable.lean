-- Prove2me | Theorems.hex_0f.hex_7a.Thm_Formalism_CoboundaryTransfers_aeval_stable
-- name    : Formalism.CoboundaryTransfers.aeval_stable
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:27:26.247297+00:00
-- url     : https://prove2.me/theorems/0f7afc17-4237-4b1f-8321-2bd1a6ac4b10
-- title:
--   Coboundary Transfers: aeval stable
-- statement:
--   The Coboundary Transfers construction uses the aeval stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CoboundaryTransfers/GammaStableTransfers/TorsionKilledCriterionHolds.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CoboundaryTransfers/GammaStableTransfers/TorsionKilledCriterionHolds.lean#L54-L68

import Definitions.hex_93.hex_c6.Def_Formalism_CoboundaryTransfers_StatementAPI
import Definitions.hex_86.hex_bb.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_TorsionKilledCriterionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.CoboundaryTransfers
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Base O A} {M : ℕ}
  {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]

theorem Formalism.CoboundaryTransfers.aeval_stable (δ : D →ₗ[O] D) (S : Submodule O D) (hS : ∀ y ∈ S, δ y ∈ S)
    (f : Polynomial O) : ∀ y ∈ S, Polynomial.aeval δ f y ∈ S := by sorry
