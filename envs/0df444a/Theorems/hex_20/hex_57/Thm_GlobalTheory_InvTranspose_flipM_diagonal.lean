-- Prove2me | Theorems.hex_20.hex_57.Thm_GlobalTheory_InvTranspose_flipM_diagonal
-- name    : GlobalTheory.InvTranspose.flipM_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:54:42.783338+00:00
-- url     : https://prove2.me/theorems/205754f4-f9c6-5f05-aa42-8790f3f0ce85
-- title:
--   Inv Transpose: flip M diagonal
-- statement:
--   The Inv Transpose construction uses the flip M diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionDualLabel.lean#L31-L36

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
variable {R : Type} [CommRing R] {n : ℕ}

theorem GlobalTheory.InvTranspose.flipM_diagonal (a : Fin n → R) : flipM (Matrix.diagonal a) = Matrix.diagonal (fun i => a i.rev) := by sorry
