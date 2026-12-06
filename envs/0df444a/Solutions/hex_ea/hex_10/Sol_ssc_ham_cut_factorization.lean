-- Prove2me | solution 1 for ssc_ham_cut_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:43.513657+00:00
-- url     : https://prove2.me/submissions/fe0b2239-d3b0-483b-a5b1-107d077d3bb8

import Definitions.hex_b9.hex_7c.Def_SscHamCuts
import Theorems.hex_a8.hex_e7.Thm_ssc_ham_rooted_cut_count
open Ssc Ssc.HamCuts

private theorem respectsClosure {V : Type*} {E : EdgeRelation V} {f : V → Bool}
    (h : Respects f E) {x y : V} (path : Relation.EqvGen E x y) : f x=f y := by
  induction path with
  | rel a b ha => exact h a b ha
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

private def liftCut {V : Type*} (root : V) (E : EdgeRelation V) :
    {f : RootedCut root // Respects f.val E} ≃
      RootedCut (Quotient.mk (Relation.EqvGen.setoid E) root) where
  toFun f := ⟨Quotient.lift f.val.val (fun _ _ h => respectsClosure f.property h),f.val.property⟩
  invFun g := ⟨⟨fun v => g.val (Quotient.mk _ v),g.property⟩,
    fun x y h => congrArg g.val (Quotient.sound (Relation.EqvGen.rel x y h))⟩
  left_inv _ := rfl
  right_inv _g := Subtype.ext (funext (fun q => Quotient.inductionOn q (fun _ => rfl)))

private theorem componentParity {V : Type*} [Fintype V] (root : V) (E : EdgeRelation V)
    [Fintype {f : RootedCut root // Respects f.val E}] :
    (Fintype.card {f : RootedCut root // Respects f.val E} : ZMod 2)=flag (Connected root E) := by
  classical
  let Q := Quotient (Relation.EqvGen.setoid E)
  let q : Q := Quotient.mk _ root
  let : Fintype Q := Fintype.ofFinite Q
  let : Nonempty Q := ⟨q⟩
  have one : Connected root E ↔ Fintype.card Q=1 := by
    constructor
    · intro connected
      have all (v : Q) : q=v := Quotient.inductionOn v (fun w => Quotient.sound (connected w))
      let : Unique Q := ⟨⟨q⟩,fun v=>(all v).symm⟩
      exact Fintype.card_unique
    · intro h
      have : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp h.le
      intro w
      exact Quotient.exact (Subsingleton.elim q (Quotient.mk _ w))
  have cardeq := Fintype.card_congr (liftCut root E)
  rw [cardeq,ssc_ham_rooted_cut_count q,Nat.cast_pow]
  by_cases h : Connected root E
  · simp [flag,h,one.mp h]
  · have pos := Fintype.card_pos (α:=Q)
    have diff : Fintype.card Q - 1 ≠ 0 := by
      have := mt one.mpr h
      omega
    have z : (2 : ZMod 2) = 0 := by decide
    simp [flag,h,diff,z]

theorem solution {V R C : Type*} [Fintype V] [DecidableEq V] [Fintype R] [Fintype C] (root : V)
    (rows : R → EdgeRelation V) (cols : C → EdgeRelation V) :
    table root rows cols=cutIncidence root rows * (cutIncidence root cols).transpose := by
  classical
  let L := cutIncidence root rows
  let D := (cutIncidence root cols).transpose
  have factor : table root rows cols=L*D := by
    ext i j
    change flag (Connected root (joined (rows i) (cols j)))=∑ f : RootedCut root, L i f * D f j
    rw [←componentParity root (joined (rows i) (cols j))]
    have same (f : RootedCut root) : L i f*D f j=flag (Respects f.val (joined (rows i) (cols j))) := by
      have hh : Respects f.val (joined (rows i) (cols j)) ↔ Respects f.val (rows i) ∧ Respects f.val (cols j) :=
        ⟨fun a => ⟨fun x y h=>a x y (Or.inl h),fun x y h=>a x y (Or.inr h)⟩,
          fun h x y edge=>edge.elim (h.1 x y) (h.2 x y)⟩
      by_cases a : Respects f.val (rows i) <;> by_cases b : Respects f.val (cols j) <;>
        simp [L,D,cutIncidence,Matrix.transpose_apply,flag,hh,a,b]
    simp_rw [same]
    rw [show (∑ f : RootedCut root, flag (Respects f.val (joined (rows i) (cols j)))) =
      ((Finset.univ.filter (fun f : RootedCut root=>Respects f.val (joined (rows i) (cols j)))).card : ZMod 2) by
        simp [flag]]
    congr 1
    exact Fintype.card_subtype _
  exact factor
