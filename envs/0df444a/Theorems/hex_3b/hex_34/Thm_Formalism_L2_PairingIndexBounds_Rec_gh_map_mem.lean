-- Prove2me | Theorems.hex_3b.hex_34.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_map_mem
-- name    : Formalism.L2.PairingIndexBounds.Rec.gh_map_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:29:16.108077+00:00
-- url     : https://prove2.me/theorems/3b3458f9-2bfd-5178-b10e-b409b82c6298
-- title:
--   Rec: gh map mem
-- statement:
--   The Rec construction uses the gh map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L20-L24

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}

theorem Formalism.L2.PairingIndexBounds.Rec.gh_map_mem {M : Type} [AddCommGroup M] [Module R M] (I : Ideal R) {Y Z : Submodule R M}
    (f : M →ₗ[R] M) (h : ∀ z ∈ Y, f z ∈ Z) {y : M} (hy : y ∈ I • Y) : f y ∈ I • Z := by sorry
