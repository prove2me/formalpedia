-- Prove2me | Theorems.hex_1f.hex_00.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_lowB_inf
-- name    : Formalism.L2.PairingIndexBounds.Rec.gh_lowB_inf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:29:14.004586+00:00
-- url     : https://prove2.me/theorems/1f00dd23-2614-5bff-914d-4a8c622f5404
-- title:
--   Rec: gh low B inf
-- statement:
--   The Rec construction uses the gh low B inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L91-L100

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

theorem Formalism.L2.PairingIndexBounds.Rec.gh_lowB_inf {Y₁ Y₂ : Submodule R (Matrix m n K)} {d₁ d₂ : R} (h₁ : LowB d₁ (Y₁ : Set (Matrix m n K)))
    (h₂ : LowB d₂ (Y₂ : Set (Matrix m n K))) :
    LowB (d₁ * d₂) ((Y₁ ⊓ Y₂ : Submodule R (Matrix m n K)) : Set (Matrix m n K)) := by sorry
