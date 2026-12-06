-- Prove2me | solution 1 for ssc_d1_extension_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:17.493+00:00
-- url     : https://prove2.me/submissions/d70bf07e-562e-4350-8eae-406558dbfedc

import Definitions.hex_71.hex_ca.Def_SscExtension
import Definitions.hex_b7.hex_c1.Def_SscContraction
import Theorems.hex_5d.hex_e3.Thm_ssc_d1_extension_base_coordinates


theorem solution (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) (f : Polynomial (Ssc.D1.Coeff I))
    (mon : f.Monic) (positive : 0 < f.natDegree) (prec : 0 < I.prec) :
    let embed := Ssc.D1.intoTower f I.ell
    let extended := Finset.univ.sum (fun x : Fin I.edges → Bool =>
      Finset.univ.prod (fun v : Fin I.left => embed (entry (.inl v) ((I.leftPort v).map x))) *
      Finset.univ.prod (fun v : Fin I.right => embed (entry (.inr v) ((I.rightPort v).map x))))
    ∀ j < I.ell, Ssc.D1.baseCoordinate mon I.ell extended j = (Ssc.D1.value I entry).coeff j := by
  classical
  let embed := Ssc.D1.intoTower f I.ell
  let total := Finset.univ.sum (fun x : Fin I.edges → Bool =>
    Finset.univ.prod (fun v : Fin I.left => entry (.inl v) ((I.leftPort v).map x)) *
    Finset.univ.prod (fun v : Fin I.right => entry (.inr v) ((I.rightPort v).map x)))
  have liftTotal : embed total = Finset.univ.sum (fun x : Fin I.edges → Bool =>
      Finset.univ.prod (fun v : Fin I.left => embed (entry (.inl v) ((I.leftPort v).map x))) *
      Finset.univ.prod (fun v : Fin I.right => embed (entry (.inr v) ((I.rightPort v).map x)))) := by
    simp only [total,map_sum,map_mul,map_prod]
  let _ : Fact (1<2^I.prec) := ⟨Nat.one_lt_pow prec.ne' (by decide)⟩
  dsimp only
  intro j hj
  rw [← liftTotal,ssc_d1_extension_base_coordinates f mon positive I.ell total j hj]
  have h := Polynomial.X_pow_dvd_iff.mp (Polynomial.dvd_modByMonic_sub total (Polynomial.X^I.ell)) j hj
  rw [Polynomial.coeff_sub,sub_eq_zero] at h
  exact h.symm
