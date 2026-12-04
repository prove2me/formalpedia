-- Prove2me | Theorems.hex_0c.hex_e4.Thm_GlobalTheory_InvTranspose_finsum_out_involution
-- name    : GlobalTheory.InvTranspose.finsum_out_involution
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:54:43.398836+00:00
-- url     : https://prove2.me/theorems/0ce46065-4890-5041-8530-fbf2185b0745
-- title:
--   Inv Transpose: finsum out involution
-- statement:
--   The Inv Transpose construction uses the finsum out involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L157-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L157-L169

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose

theorem GlobalTheory.InvTranspose.finsum_out_involution {G : Type} [Group G] (K : Subgroup G) (t : G →* G) (ht : ∀ g, t (t g) = g)
    (hK : ∀ k ∈ K, t k ∈ K) (F : G → ℂ) (hF : ∀ g, ∀ k ∈ K, F (g * k) = F g) :
    ∑ᶠ x : G ⧸ K, F (t x.out) = ∑ᶠ x : G ⧸ K, F x.out := by sorry
