-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.preimage_DL_mu
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:39:28.132876+00:00
-- url     : https://prove2.me/submissions/7e0c7471-aa83-4df8-85fe-9ac669a18da6

import Mathlib
import Definitions.hex_cc.hex_57.Def_WeilConjectures_TraceFormula_ProjMuFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.preimage_DL_mu`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type} [CommRing R]

variable {N : ℕ}

/-- Preimage of an evaluation locus under multiplication -/
theorem _root_.solution (x : R) :
    μ R N ⁻¹ᵁ DL (evW (N + 1) x) = p₁ R N ⁻¹ᵁ DL (evW N x) ⊓ p₂ R N ⁻¹ᵁ DL (evW 1 x) := by
  have key : ∀ ie, μ R N ⁻¹ᵁ DL (evW (N + 1) x) ⊓ VS ie =
      (p₁ R N ⁻¹ᵁ DL (evW N x) ⊓ VS ie) ⊓ (p₂ R N ⁻¹ᵁ DL (evW 1 x) ⊓ VS ie) := by
    intro ie
    let y := pullR (πS R N) (VS (R := R) (N := N) ie) x
    let P := vecPoly (xS (R := R) (N := N) (V := VS ie) ie.1 inf_le_left)
    let Q := vecPoly (yS (R := R) (N := N) (V := VS ie) ie.2 inf_le_right)
    have h0 := (describes_μ ie).preimage_DL (evW (N + 1) x)
    have h1 := (Describes.of_le (p₁ R N) ie.1 (inf_le_left : VS ie ≤ _)).preimage_DL (evW N x)
    have h2 := (Describes.of_le (p₂ R N) ie.2 (inf_le_right : VS ie ≤ _)).preimage_DL (evW 1 x)
    rw [pullR_evW_sum, μ_π] at h0
    rw [pullR_evW_sum, sum_pow_mul_eq_eval] at h1 h2
    rw [← pullback.condition] at h2
    have hdeg : (P * Q).natDegree ≤ N + 1 :=
      (Polynomial.natDegree_mul_le).trans (add_le_add (natDegree_vecPoly_le _)
        (natDegree_vecPoly_le _))
    have h0' : μ R N ⁻¹ᵁ DL (evW (N + 1) x) ⊓ VS ie = (SP R N).basicOpen ((P * Q).eval y) := by
      rw [h0, ← sum_pow_mul_coeff_eq_eval y (P * Q) hdeg]
      rfl
    rw [h0', h1, h2, Polynomial.eval_mul, Scheme.basicOpen_mul]
  have key' : ∀ ie, μ R N ⁻¹ᵁ DL (evW (N + 1) x) ⊓ VS ie =
      (p₁ R N ⁻¹ᵁ DL (evW N x) ⊓ p₂ R N ⁻¹ᵁ DL (evW 1 x)) ⊓ VS ie := by
    intro ie
    rw [key]
    exact (inf_inf_distrib_right _ _ _).symm
  calc μ R N ⁻¹ᵁ DL (evW (N + 1) x) = μ R N ⁻¹ᵁ DL (evW (N + 1) x) ⊓ ⨆ ie, VS ie := by
        rw [iSup_VS, inf_top_eq]
    _ = ⨆ ie, μ R N ⁻¹ᵁ DL (evW (N + 1) x) ⊓ VS ie := inf_iSup_eq _ _
    _ = ⨆ ie, (p₁ R N ⁻¹ᵁ DL (evW N x) ⊓ p₂ R N ⁻¹ᵁ DL (evW 1 x)) ⊓ VS ie := by simp_rw [key']
    _ = _ := by rw [← inf_iSup_eq, iSup_VS, inf_top_eq]

end WeilConjectures.TraceFormula.Proj
end

end
