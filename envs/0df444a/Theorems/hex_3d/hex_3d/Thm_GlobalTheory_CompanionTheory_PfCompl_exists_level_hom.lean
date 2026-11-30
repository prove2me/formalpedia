-- Prove2me | Theorems.hex_3d.hex_3d.Thm_GlobalTheory_CompanionTheory_PfCompl_exists_level_hom
-- name    : GlobalTheory.CompanionTheory.PfCompl.exists_level_hom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:12.940981+00:00
-- url     : https://prove2.me/theorems/3d3d82de-3549-4df7-94f0-bcab20bbedf8
-- title:
--   Pf Compl: exists level hom
-- statement:
--   The Pf Compl construction uses the exists level hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueCompEq.lean#L9-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUniqueCompEq.lean#L9-L39

import Mathlib
import Definitions.hex_e9.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PfCompl
open Ideal
variable {B T T₁ : Type*} [CommRing B] [CommRing T] [CommRing T₁]

theorem GlobalTheory.CompanionTheory.PfCompl.exists_level_hom (π : B) (g : B →+* T) (x : B →+* T₁) (M : ℕ)
    (hsurj : ∀ y : T, ∃ b, y - g b ∈ span {g π ^ M})
    (hinj : ∀ b, g b ∈ span {g π ^ M} → b ∈ span {π ^ M}) :
    ∃ f : T →+* T₁ ⧸ (span {x π}) ^ M,
      ∀ y b, y - g b ∈ span {g π ^ M} → f y = Ideal.Quotient.mk _ (x b) := by sorry
