-- Prove2me | solution 1 for ssc_d1_extension_entry_lift
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:17.514712+00:00
-- url     : https://prove2.me/submissions/e8289472-7af9-4176-b258-d52d100be980

import Definitions.hex_71.hex_ca.Def_SscExtension
import Theorems.hex_d7.hex_dd.Thm_ssc_d1_extension_reduction
private theorem coord_fill {R : Type} [CommRing R] {g : Polynomial R} (mon : g.Monic)
    (v : ℕ → R) (i : ℕ) (hi : i<g.natDegree) :
    ((AdjoinRoot.modByMonicHom mon) (Ssc.D1.fromCoordinates mon v)).coeff i = v i := by
  let k : Fin g.natDegree := ⟨i,hi⟩
  change (AdjoinRoot.powerBasisAux' mon).repr ((AdjoinRoot.powerBasisAux' mon).repr.symm _) k = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem coord_ext {R : Type} [CommRing R] {g : Polynomial R} (mon : g.Monic)
    (ell : ℕ) (x y : Ssc.D1.CoefficientTower g ell)
    (eq : ∀ j < ell, ∀ i < g.natDegree,
      Ssc.D1.towerCoordinate mon ell x j i = Ssc.D1.towerCoordinate mon ell y j i) : x=y := by
  apply (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow ell)).repr.injective
  ext j
  apply (AdjoinRoot.powerBasisAux' mon).repr.injective
  ext i
  exact eq j (j.isLt.trans_le (Polynomial.natDegree_X_pow_le _)) i i.isLt

private theorem nontrivialExt {f : Polynomial ℤ} (mon : f.Monic) (pos : 0 < f.natDegree) :
    Nontrivial (AdjoinRoot f) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro top
  have unit := Ideal.span_singleton_eq_top.mp top
  simp [mon.eq_one_of_isUnit unit] at pos

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (positive : 0 < f.natDegree)
    (ell p : ℕ) (x : Ssc.D1.TruncatedExtension f p ell) :
    let z := Ssc.D1.canonicalIntegerLift mon ell p x
    let atPrec := fun q => Ssc.D1.mapTower (Int.castRingHom (Ssc.D1.Scalars q)) f
      (f.map (Int.castRingHom (Ssc.D1.Scalars q))) rfl ell z
    atPrec p=x ∧ ∀ q ≥ p, ∀ j < ell, ∀ i < f.natDegree,
      (Ssc.D1.towerCoordinate (mon.map _) ell (atPrec q) j i).val =
        (Ssc.D1.towerCoordinate (mon.map _) ell x j i).val := by
  let _ := nontrivialExt mon positive
  let z := Ssc.D1.canonicalIntegerLift mon ell p x
  let atPrec := fun q => Ssc.D1.mapTower (Int.castRingHom (Ssc.D1.Scalars q)) f
    (f.map (Int.castRingHom (Ssc.D1.Scalars q))) rfl ell z
  let v := fun j i => (Ssc.D1.towerCoordinate (mon.map _) ell x j i).val
  have original (j i : ℕ) (hj : j<ell) (hi : i<f.natDegree) : Ssc.D1.towerCoordinate mon ell z j i = (v j i:ℤ) := by
    unfold Ssc.D1.towerCoordinate
    dsimp only [z,Ssc.D1.canonicalIntegerLift]
    rw [coord_fill (Polynomial.monic_X_pow ell) _ j (by simpa using hj), coord_fill mon _ i hi]
  have coord (q j i : ℕ) (hj : j<ell) (hi : i<f.natDegree) :
      Ssc.D1.towerCoordinate (mon.map _) ell (atPrec q) j i = (v j i:Ssc.D1.Scalars q) := by
    unfold atPrec
    rw [ssc_d1_extension_reduction _ _ _ rfl mon, original j i hj hi]
    simp
  constructor
  · apply coord_ext (mon.map _) ell
    intro j hj i hi
    have bound : i<f.natDegree := hi.trans_le (Polynomial.natDegree_map_le ..)
    rw [coord p j i hj bound]
    exact ZMod.natCast_zmod_val _
  · intro q le j hj i hi
    change (Ssc.D1.towerCoordinate _ ell (atPrec q) j i).val = v j i
    rw [coord q j i hj hi]
    apply ZMod.val_natCast_of_lt
    have h : v j i<2^(p+1) := ZMod.val_lt _
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ le))
