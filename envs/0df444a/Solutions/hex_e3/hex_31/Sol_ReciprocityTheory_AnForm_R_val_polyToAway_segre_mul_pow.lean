-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.val_polyToAway_segre_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:25:12.622857+00:00
-- url     : https://prove2.me/submissions/dfe585f7-2c30-46cb-98d3-f914b273b760

import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Theorems.hex_41.hex_b1.Thm_ReciprocityTheory_AnForm_R_mk_prod_chartUpd
import Theorems.hex_25.hex_be.Thm_ReciprocityTheory_AnForm_R_val_polyToAway_X
import Theorems.hex_54.hex_c3.Thm_ReciprocityTheory_AnForm_R_val_polyToAway_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (hP : IsMultiHomogIdeal P) (p : (k : K) → ι k)
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution {g : MvPolynomial ((k : K) → ι k) ℂ} {d : ℕ}
    (hg : g.IsHomogeneous d) :
    letI := segreGraded hP
    (polyToAway hP p (segreMap g)).val * algebraMap _ (Localization.Away (segreW P p)) (segreW P p) ^ d =
      algebraMap _ (Localization.Away (segreW P p)) (Ideal.Quotient.mk (segreIdeal P) g) := by
  classical
  letI := segreGraded hP
  let W := algebraMap (MvPolynomial ((k : K) → ι k) ℂ ⧸ segreIdeal P) (Localization.Away (segreW P p))
    (segreW P p)
  let ψ : MvPolynomial (Σ k, ι k) ℂ →+* Localization.Away (segreW P p) :=
    (algebraMap (HomogeneousLocalization.Away (segreGrading P) (segreW P p))
      (Localization.Away (segreW P p))).comp (polyToAway hP p)
  let σ' : MvPolynomial ((k : K) → ι k) ℂ →+* Localization.Away (segreW P p) :=
    (algebraMap (MvPolynomial ((k : K) → ι k) ℂ ⧸ segreIdeal P) (Localization.Away (segreW P p))).comp
      (Ideal.Quotient.mk (segreIdeal P))
  let ψ' : MvPolynomial ((k : K) → ι k) ℂ →+* Localization.Away (segreW P p) :=
    ψ.comp (segreMap : MvPolynomial ((k : K) → ι k) ℂ →ₐ[ℂ] MvPolynomial (Σ k, ι k) ℂ).toRingHom
  have hψ : ∀ g, ψ g = (polyToAway hP p g).val := fun g => HomogeneousLocalization.algebraMap_apply _
  have hU : IsUnit W := IsLocalization.Away.algebraMap_isUnit _
  have hn : Fintype.card K - 1 + 1 = Fintype.card K := Nat.sub_add_cancel Fintype.card_pos

  have hXq : ∀ q : Σ k, ι k, ψ (X q) * W = σ' (X (chartUpd p q)) := by
    intro q
    have hs := IsLocalization.mk'_spec (Localization.Away (segreW P p)) (segreW P (chartUpd p q))
      (⟨segreW P p, Submonoid.mem_powers _⟩ : Submonoid.powers (segreW P p))
    rw [hψ, val_polyToAway_X hP p q]
    exact hs
  have hA : ∀ v : (k : K) → ι k, ψ' (X v) * W = σ' (X v) := by
    intro v
    apply (hU.pow (Fintype.card K - 1)).mul_right_cancel
    have e1 : ψ' (X v) * W * W ^ (Fintype.card K - 1) = ∏ k, (ψ (X ⟨k, v k⟩) * W) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc, ← pow_succ', hn]
      simp [ψ', segreMap, map_prod]
    rw [e1, Finset.prod_congr rfl fun k _ => hXq ⟨k, v k⟩, ← map_prod]
    simp only [σ', RingHom.comp_apply]
    rw [mk_prod_chartUpd p v, map_mul, map_mul, map_pow, map_pow]
  have hC : ∀ r, ψ' (C r) = σ' (C r) := fun r => by
    have e : segreMap (C r : MvPolynomial ((k : K) → ι k) ℂ) = C r := by simp [segreMap]
    show ψ (segreMap (C r)) = σ' (C r)
    rw [e, hψ, val_polyToAway_C hP p r]
    rfl
  have key : ∀ m ∈ g.support, ψ' (monomial m (coeff m g)) * W ^ d = σ' (monomial m (coeff m g)) := by
    intro m hm
    have hdeg : ∑ v ∈ m.support, m v = d := by
      have h1 := hg (mem_support_iff.1 hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    have hW : W ^ d = m.prod (fun _ e => W ^ e) := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hW, monomial_eq, map_mul, map_mul, map_finsuppProd, map_finsuppProd, mul_assoc,
      ← Finsupp.prod_mul]
    simp only [map_pow, ← mul_pow, hA, hC]
  show ψ' g * W ^ d = σ' g
  calc ψ' g * W ^ d = (∑ m ∈ g.support, ψ' (monomial m (coeff m g))) * W ^ d := by
        rw [← map_sum, ← g.as_sum]
    _ = ∑ m ∈ g.support, ψ' (monomial m (coeff m g)) * W ^ d := Finset.sum_mul _ _ _
    _ = ∑ m ∈ g.support, σ' (monomial m (coeff m g)) := Finset.sum_congr rfl key
    _ = σ' g := by rw [← map_sum, ← g.as_sum]
end ReciprocityTheory.AnForm.R
