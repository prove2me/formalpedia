-- Prove2me | solution 1 for Polynomial.henselianOrigin_iInf_variable_powers_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:11:49.871337+00:00
-- url     : https://prove2.me/submissions/81ae6d62-801e-4a23-8123-ff7c91def948

import Mathlib
import Theorems.hex_3d.hex_96.Thm_Polynomial_henselianOrigin_local_noetherian_variable

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianOrigin_iInf_variable_powers_eq_bot`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u

namespace Polynomial

/-- $\bigcap_nt^nR\langle t\rangle=0$ -/
theorem _root_.solution
    (R : Type u) [hRing : CommRing R] [hLocal : IsLocalRing R]
    [hNoetherian : IsNoetherianRing R] :
    (⨅ n : ℕ, (Ideal.span
      {algebraMap R[X] (henselianOrigin R) (X : R[X])}) ^ n) = ⊥ := by
  obtain ⟨hOriginLocal, hOriginNoeth, hVariable⟩ :=
    henselianOrigin_local_noetherian_variable R
  letI instOriginLocal : IsLocalRing (henselianOrigin R) := hOriginLocal
  letI instOriginNoeth : IsNoetherianRing (henselianOrigin R) := hOriginNoeth
  have hle : Ideal.span {algebraMap R[X] (henselianOrigin R) (X : R[X])} ≤
      IsLocalRing.maximalIdeal (henselianOrigin R) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hVariable
  have hproper : Ideal.span {algebraMap R[X] (henselianOrigin R) (X : R[X])} ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal (henselianOrigin R)).ne_top hle
  exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ hproper

end Polynomial
end

end
