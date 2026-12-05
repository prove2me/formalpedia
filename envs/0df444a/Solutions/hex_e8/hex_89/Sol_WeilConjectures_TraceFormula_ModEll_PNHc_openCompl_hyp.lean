-- Prove2me | solution 1 for WeilConjectures.TraceFormula.ModEll.PNHc.openCompl_hyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:15:11.173439+00:00
-- url     : https://prove2.me/submissions/6b2e6245-fe04-4888-b91e-2f3a38db7fa2

import Mathlib
import Definitions.hex_28.hex_51.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyper

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.ModEll.PNHc.openCompl_hyp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) R
local notation "ℬ" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- The complement of the hyperplane is the standard affine chart -/
theorem _root_.solution : openCompl (hyp R n) = DX R (n + 1) (Fin.last (n + 1)) := by
  ext x
  change x ∉ Set.range (hyp R n) ↔ x ∈ Proj.basicOpen 𝒜 (X (Fin.last (n + 1)))
  constructor
  · intro hx
    by_contra hx'
    apply hx
    rw [Proj.mem_basicOpen, not_not] at hx'
    refine ⟨⟨x.asHomogeneousIdeal.comap (hypSec R n), x.isPrime.comap (hypSec R n), ?_⟩, ?_⟩
    · intro hle
      apply x.not_irrelevant_le
      rw [← _root_.toIdeal_le_toIdeal_iff]
      refine (ProjSpace.irrelevant_le_span_X R (n + 1)).trans (Ideal.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => exact hx'
      | cast j =>
        have hj : (X j : MvPolynomial (Fin (n + 1)) R) ∈ HomogeneousIdeal.irrelevant ℬ := by
          rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
            DirectSum.decompose_of_mem_ne ℬ (ProjSpace.X_mem_one R n _) one_ne_zero]
        have h2 : hypSec R n (X j) ∈ x.asHomogeneousIdeal := hle hj
        simpa [hypSec] using h2
    · apply ProjectiveSpectrum.ext
      apply HomogeneousIdeal.ext
      ext a
      change hypSec R n (hypHom R n a) ∈ x.asHomogeneousIdeal ↔ a ∈ x.asHomogeneousIdeal
      have hs := sub_mem_span_X_last R n a
      have hX : Ideal.span {(X (Fin.last (n + 1)) : MvPolynomial _ R)} ≤
          x.asHomogeneousIdeal.toIdeal := Ideal.span_le.mpr (by simpa using hx')
      have hm := hX hs
      constructor
      · intro h
        have := Ideal.add_mem _ hm h
        simpa using this
      · intro h
        have := Ideal.sub_mem _ h hm
        simpa using this
  · rintro hx ⟨y, rfl⟩
    have : y ∈ (hyp R n) ⁻¹ᵁ Proj.basicOpen 𝒜 (X (Fin.last (n + 1))) := hx
    rw [hyp, Proj.map_preimage_basicOpen, hypHom_X_last, Proj.basicOpen_zero] at this
    exact this

end WeilConjectures.TraceFormula.ModEll.PNHc
end

end
