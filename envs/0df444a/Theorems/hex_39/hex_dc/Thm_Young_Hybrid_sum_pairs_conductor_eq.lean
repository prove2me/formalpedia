-- Prove2me | Theorems.hex_39.hex_dc.Thm_Young_Hybrid_sum_pairs_conductor_eq
-- name    : Young.Hybrid.sum_pairs_conductor_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:03.097054+00:00
-- url     : https://prove2.me/theorems/39dcb686-6768-54c7-871f-84c402ce1dc0
-- title:
--   Corollary 4.7
-- statement:
--   **Corollary 4.7** (separation of variables).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `CharPairs`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/CharPairs.lean#L83-L124

import Definitions.hex_11.hex_ba.Def_Young_Hybrid_CharPairs
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Mathlib

open Finset DirichletCharacter
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {q r : ℕ} [NeZero q] [NeZero r]
open scoped Classical

theorem Young.Hybrid.sum_pairs_conductor_eq (hr : r ∣ q)
    (F : DirichletCharacter ℂ q → DirichletCharacter ℂ q → ℂ) :
    ∑ χ₁, ∑ χ₂ ∈ univ.filter (fun χ₂ ↦ (χ₁⁻¹ * χ₂).conductor = r), F χ₁ χ₂ =
      (Fintype.card (DirichletCharacter ℂ r) : ℂ)⁻¹ *
        ∑ γ : DirichletCharacter ℂ q, ∑ u : (ZMod r)ˣ, cPrim r u *
          ∑ ψ₁ : DirichletCharacter ℂ r, ∑ ψ₂ : DirichletCharacter ℂ r,
            ψ₁⁻¹ u * ψ₂ u * F (γ * changeLevel hr ψ₁) (γ * changeLevel hr ψ₂) := by sorry
