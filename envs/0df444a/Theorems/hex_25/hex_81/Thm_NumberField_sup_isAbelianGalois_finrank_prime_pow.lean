-- Prove2me | Theorems.hex_25.hex_81.Thm_NumberField_sup_isAbelianGalois_finrank_prime_pow
-- name    : NumberField.sup_isAbelianGalois_finrank_prime_pow
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-19T02:05:01.006588+00:00
-- url     : https://prove2.me/theorems/2581c067-40dd-593d-b4ec-728d9593e583
-- title:
--   sup isAbelianGalois finrank prime pow
-- statement:
--   Let $E,F$ be finite abelian Galois extensions of $\mathbb{Q}$ inside a field $\Omega$, of degrees $p^k$ and $p^b$. Then the compositum $E F$ is abelian Galois over $\mathbb{Q}$ of degree a power of $p$ (its Galois group embeds in $\mathrm{Gal}(E/\mathbb{Q})\times \mathrm{Gal}(F/\mathbb{Q})$).
-- source:
--   Kronecker-Weber style reduction step (inertia field of an abelian p-power extension); child lemma of NumberField.exists_isUnramifiedIn_le_sup_of_prime_ne

import Mathlib
open NumberField

theorem NumberField.sup_isAbelianGalois_finrank_prime_pow {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (p : ℕ) (hp : p.Prime)
    (E F : IntermediateField ℚ Ω) [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    [IsAbelianGalois ℚ E] [IsAbelianGalois ℚ F] (k b : ℕ)
    (hE : Module.finrank ℚ E = p ^ k) (hF : Module.finrank ℚ F = p ^ b) :
    IsAbelianGalois ℚ ↥(E ⊔ F) ∧ ∃ m : ℕ, Module.finrank ℚ ↥(E ⊔ F) = p ^ m := by sorry
