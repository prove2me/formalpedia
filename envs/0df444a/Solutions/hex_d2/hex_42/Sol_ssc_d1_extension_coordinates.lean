-- Prove2me | solution 1 for ssc_d1_extension_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:06.617765+00:00
-- url     : https://prove2.me/submissions/4b98be99-f7ee-400b-8a7f-07f4674f8bf6

import Definitions.hex_71.hex_ca.Def_SscExtension
import Theorems.hex_b9.hex_90.Thm_ssc_d1_extension_polynomial
import Theorems.hex_79.hex_c0.Thm_ssc_d1_extension_points
private theorem properQuotient {R : Type} [CommRing R] [Nontrivial R]
    (g : Polynomial R) (mon : g.Monic) (pos : 0 < g.natDegree) : Nontrivial (AdjoinRoot g) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro top
  have unit := Ideal.span_singleton_eq_top.mp top
  simp [mon.eq_one_of_isUnit unit] at pos

private noncomputable def vector {R : Type} [CommRing R]
    (g : Polynomial R) (mon : g.Monic) {n : ℕ} (deg : g.natDegree=n) :
    AdjoinRoot g ≃ (Fin n → R) :=
  ((AdjoinRoot.powerBasisAux' mon).repr.toEquiv.trans Finsupp.equivFunOnFinite).trans
    (Equiv.arrowCongr (finCongr deg) (Equiv.refl R))

theorem solution (e : ℕ) (he : 0 < e) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree=e ∧ (∀ j, f.coeff j=0 ∨ f.coeff j=1) ∧
      ∀ p ell : ℕ, 0 < ell →
        Nonempty (Ssc.D1.TruncatedExtension f p ell ≃ (Fin ell → Fin e → Ssc.D1.Scalars p)) ∧
        let g := f.map (Int.castRingHom (Ssc.D1.Scalars p))
        let V := (Polynomial.X : Polynomial (Ssc.D1.Extension f p))^ell
        let point := fun word : Fin e → Bool => AdjoinRoot.of V (AdjoinRoot.mk g (Ssc.D1.binaryPoint word))
        ∀ x y : Fin e → Bool, x≠y → IsUnit (point x-point y) := by
  obtain ⟨f,mon,deg,bits,irr⟩ := ssc_d1_extension_polynomial e he
  refine ⟨f,mon,deg,bits,?_⟩
  intro p ell epos
  let _ : Fact (1<2^(p+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero p) (by decide)⟩
  let g := f.map (Int.castRingHom (Ssc.D1.Scalars p))
  have dg : g.natDegree=e :=
    (Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (mon.leadingCoeff ▸ isUnit_one)).trans deg
  have mg : g.Monic := mon.map _
  let _ : Nontrivial (Ssc.D1.Extension f p) := properQuotient g mg (dg ▸ he)
  let V := (Polynomial.X : Polynomial (Ssc.D1.Extension f p))^ell
  have dV : V.natDegree=ell := by simp [V]
  have reduced : g.map (Ssc.D1.reduction p)=f.map (Int.castRingHom (ZMod 2)) := by ext n; simp [g]
  have smallDeg : (g.map (Ssc.D1.reduction p)).natDegree=e := by
    rw [reduced]
    exact (Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (mon.leadingCoeff ▸ isUnit_one)).trans deg
  refine ⟨⟨(vector V (Polynomial.monic_X_pow _) dV).trans
    (Equiv.piCongrRight (fun _ => vector g mg dg))⟩,?_⟩
  dsimp only
  intro x y neq
  have h := ssc_d1_extension_points he p g (reduced ▸ irr) smallDeg x y neq
  simpa only [map_sub] using h.map (AdjoinRoot.of V)
