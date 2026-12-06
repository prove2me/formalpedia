-- Prove2me | solution 1 for ssc_d1_frozen_entry
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:24.733602+00:00
-- url     : https://prove2.me/submissions/320aa5a5-2776-4332-b950-1bcb39781337

import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork
import Theorems.hex_3e.hex_6c.Thm_ssc_d1_call_coordinate
private theorem coordinate_fill {R : Type} [CommRing R] {g : Polynomial R} (mon : g.Monic)
    (c : ℕ → R) (i : ℕ) (hi : i<g.natDegree) :
    ((AdjoinRoot.modByMonicHom mon) (Ssc.D1.fromCoordinates mon c)).coeff i=c i := by
  let k : Fin g.natDegree := ⟨i,hi⟩
  change (AdjoinRoot.powerBasisAux' mon).repr ((AdjoinRoot.powerBasisAux' mon).repr.symm _) k=_
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (pos : 0<f.natDegree) (ell p : ℕ) (x : Ssc.D1.modularTower f ell p) :
    let frozen := Ssc.D1.freezeEntry mon ell p x
    Ssc.D1.towerTransfer (Ssc.D1.residueHom p) f ell frozen=x ∧
      ∀ q, ∀ j<ell, ∀ i<f.natDegree,
        Ssc.D1.towerCoordinate (mon.map _) ell (Ssc.D1.towerTransfer (Ssc.D1.residueHom q) f ell frozen) j i =
          ((Ssc.D1.towerCoordinate (mon.map _) ell x j i).val : ZMod (2^q)) := by
  classical
  let red := fun q => Ssc.D1.towerTransfer (Ssc.D1.residueHom q) f ell
  let M := Ssc.D1.integralModulus f Ssc.D1.dyadicIntegers
  have mm : M.Monic := mon.map _
  have md : M.natDegree=f.natDegree := mon.natDegree_map _
  let _ : Nontrivial (AdjoinRoot M) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro top
    have one := mm.eq_one_of_isUnit (Ideal.span_singleton_eq_top.mp top)
    simp [one] at md
    omega
  let frozen := Ssc.D1.freezeEntry mon ell p x
  have coords (q j i : ℕ) (hj : j<ell) (hi : i<f.natDegree) :
      Ssc.D1.towerCoordinate (mon.map _) ell (red q frozen) j i =
        ((Ssc.D1.towerCoordinate (mon.map _) ell x j i).val : ZMod (2^q)) := by
    rw [(ssc_d1_call_coordinate (Ssc.D1.residueHom q) f mon ell).1]
    change Ssc.D1.residueHom q (((AdjoinRoot.modByMonicHom mm)
      (((AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow ell)) frozen).coeff j)).coeff i)=_
    dsimp only [frozen,Ssc.D1.freezeEntry,Ssc.D1.coordinateValue]
    rw [coordinate_fill (Polynomial.monic_X_pow ell) _ j (by simpa using hj),
      coordinate_fill mm _ i (md ▸ hi)]
    exact map_natCast (Ssc.D1.residueHom q) _
  dsimp only
  refine ⟨?_,fun q j hj i hi => coords q j i hj hi⟩
  apply (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow ell)).repr.injective
  ext j
  apply (AdjoinRoot.powerBasisAux' (mon.map _)).repr.injective
  ext i
  exact (coords p j i (j.isLt.trans_le (Polynomial.natDegree_X_pow_le _))
    (i.isLt.trans_le (Polynomial.natDegree_map_le ..))).trans (ZMod.natCast_zmod_val _)
