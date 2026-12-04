-- Prove2me | Theorems.hex_2b.hex_c5.Thm_UpperTheory_V_Af_Gk_hasPairing_of_herm
-- name    : UpperTheory.V.Af.Gk.hasPairing_of_herm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:46:20.385041+00:00
-- url     : https://prove2.me/theorems/2bc53902-5ca5-5b59-9bcc-4d59bbe8a82c
-- title:
--   Gk: has Pairing of herm
-- statement:
--   The Gk construction uses the has Pairing of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/HasPairingOfHerm.lean#L108-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HeckeAdjoints/HasPairingOfHerm.lean#L108-L125

import Mathlib
import Definitions.hex_f4.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDual2
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_9a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_HasPairingOfHerm
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Formalism.L2.Host UpperTheory.V.TR
open GlobalTheory.CuspRep (GA Af invT locGL)
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Gk
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}

theorem UpperTheory.V.Af.Gk.hasPairing_of_herm {π : TR.CuspSub E a} {H : π.V →ₗ⋆[ℂ] π.V →ₗ[ℂ] ℂ} (hH : IsHerm π H)
    (D : π.dual.V ≃ₗ⋆[ℂ] π.V) (hD : ∀ o φ, D (π.dual.op o φ) = π.op o (D φ)) : HasPairing π := by sorry
