-- Prove2me | solution 1 for ssc_d1_extension_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.4461+00:00
-- url     : https://prove2.me/submissions/2a0ba155-29f1-4aef-8b00-ef7faa7ce84b

import Definitions.hex_71.hex_ca.Def_SscExtension
private theorem changeRepresentative {R S : Type} [CommRing R] [CommRing S]
    (h : R →+* S) (f : Polynomial R) (g : Polynomial S) (eqn : f.map h=g)
    (mon : f.Monic) (x : AdjoinRoot f) :
    (AdjoinRoot.modByMonicHom (eqn ▸ mon.map h))
      (AdjoinRoot.map h f g (eqn ▸ dvd_refl _) x) =
      ((AdjoinRoot.modByMonicHom mon) x).map h := by
  subst g
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  have commutes (v : Polynomial R) :
      (AdjoinRoot.map h f (f.map h) (dvd_refl _)) (AdjoinRoot.mk f v) =
        AdjoinRoot.mk (f.map h) (v.map h) := by
    induction v using Polynomial.induction_on' with
    | add u v hu hv => simp [hu,hv]
    | monomial n c =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  rw [commutes,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,Polynomial.map_modByMonic h mon]

theorem solution {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (f : Polynomial R) (g : Polynomial S) (eqn : f.map h=g) (mon : f.Monic) (ell : ℕ)
    (x : Ssc.D1.CoefficientTower f ell) (j i : ℕ) :
    Ssc.D1.towerCoordinate (eqn ▸ mon.map h) ell (Ssc.D1.mapTower h f g eqn ell x) j i =
      h (Ssc.D1.towerCoordinate mon ell x j i) := by
  let inner := AdjoinRoot.map h f g (eqn ▸ dvd_refl _)
  let V := (Polynomial.X : Polynomial (AdjoinRoot f))^ell
  let W := (Polynomial.X : Polynomial (AdjoinRoot g))^ell
  have liftV : V.map inner=W := by simp [V,W]
  have outer := changeRepresentative inner V W liftV (Polynomial.monic_X_pow ell) x
  have atJ := congrArg (fun v : Polynomial (AdjoinRoot g) => v.coeff j) outer
  rw [Polynomial.coeff_map] at atJ
  unfold Ssc.D1.towerCoordinate
  change (((AdjoinRoot.modByMonicHom _) (((AdjoinRoot.modByMonicHom _)
    (AdjoinRoot.map inner V W (liftV ▸ dvd_refl _) x)).coeff j)).coeff i) = _
  rw [atJ,changeRepresentative h f g eqn mon,Polynomial.coeff_map]
