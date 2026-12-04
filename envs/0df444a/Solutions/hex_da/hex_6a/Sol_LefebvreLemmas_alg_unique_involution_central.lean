-- Prove2me | solution 1 for LefebvreLemmas.alg_unique_involution_central
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:41:26.354502+00:00
-- url     : https://prove2.me/submissions/7f330488-6164-42b7-bbd8-22647df419a7

import Mathlib

set_option autoImplicit false
theorem solution {G : Type*} [Group G] (t : G) (ht : orderOf t = 2)
    (huniq : ∀ s : G, orderOf s = 2 → s = t) (g : G) : g * t = t * g := by
  have hs : SemiconjBy g t (g * t * g⁻¹) := by unfold SemiconjBy; group
  have he := huniq (g * t * g⁻¹) ((SemiconjBy.orderOf_eq g hs).symm.trans ht)
  simpa [mul_assoc] using congrArg (fun z => z * g) he
