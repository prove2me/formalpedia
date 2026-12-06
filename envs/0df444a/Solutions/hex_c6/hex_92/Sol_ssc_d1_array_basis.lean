-- Prove2me | solution 1 for ssc_d1_array_basis
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:01.451841+00:00
-- url     : https://prove2.me/submissions/4698a151-5f01-43ec-be06-d369badb3cbf

import Definitions.hex_7c.hex_21.Def_SscRingCode


theorem solution {R : Type} [CommRing R] (f : Polynomial R) (mon : f.Monic) (n : ℕ) (degree : f.natDegree=n) :
    let read := Ssc.D1.RingCode.evaluate (n:=n) (AdjoinRoot.of f) (AdjoinRoot.root f)
    Function.Bijective read ∧ ∀ (x : Vector R n) (i : Fin n),
      ((AdjoinRoot.modByMonicHom mon) (read x)).coeff i.val=x.get i := by
  classical
  subst n
  let read := Ssc.D1.RingCode.evaluate (n:=f.natDegree) (AdjoinRoot.of f) (AdjoinRoot.root f)
  let B := AdjoinRoot.powerBasisAux' mon
  have coeff (x : Vector R f.natDegree) (i : Fin f.natDegree) :
      ((AdjoinRoot.modByMonicHom mon) (read x)).coeff i.val=x.get i := by
    let c := Finsupp.equivFunOnFinite.symm x.get
    have repr : B.repr.symm c=read x := by
      rw [AdjoinRoot.powerBasisAux'_repr_symm_apply,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
      rfl
    change B.repr (read x) i=x.get i
    rw [←repr,LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨⟨?_,?_⟩,coeff⟩
  · intro x y eqv
    apply Vector.ext
    intro i hi
    let j : Fin f.natDegree := ⟨i,hi⟩
    exact (coeff x j).symm.trans ((congrArg (fun a => ((AdjoinRoot.modByMonicHom mon) a).coeff i) eqv).trans (coeff y j))
  · intro a
    let x := Vector.ofFn (fun i : Fin f.natDegree => ((AdjoinRoot.modByMonicHom mon) a).coeff i.val)
    refine ⟨x,B.repr.injective ?_⟩
    ext i
    change ((AdjoinRoot.modByMonicHom mon) (read x)).coeff i.val=_
    rw [coeff]
    change (Vector.ofFn _)[i.val]=_
    simp [B]
