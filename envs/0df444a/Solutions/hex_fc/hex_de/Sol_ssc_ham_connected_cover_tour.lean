-- Prove2me | solution 1 for ssc_ham_connected_cover_tour
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:03.992229+00:00
-- url     : https://prove2.me/submissions/9f061a79-35f4-4082-bdba-c00ed56f10fe

import Definitions.hex_18.hex_52.Def_SscArcLabels
import Mathlib.GroupTheory.Perm.Cycle.Basic
open Ssc Ssc.HamCuts

theorem solution {m n : ℕ} (src dst : Fin m → Fin (n+1)) (root : Fin (n+1)) (G S : Finset (Fin m))
    (valid : Valid src dst G S) (allTails : S.image src=Finset.univ)
    (connected : Connected root (arcRelation src dst S)) : Hamiltonian (graphOf src dst S) := by
  classical
  have pick (x : Fin (n+1)) : ∃ e∈S, src e=x := Finset.mem_image.mp (allTails ▸ Finset.mem_univ x)
  choose edge present tail using pick
  let next (x : Fin (n+1)) := dst (edge x)
  have inj : Function.Injective next := by
    intro x y eq
    have same := valid.2.2 (present x) (present y) eq
    exact (tail x).symm.trans ((congrArg src same).trans (tail y))
  let perm : Equiv.Perm (Fin (n+1)) := Equiv.ofBijective next ⟨inj,Finite.surjective_of_injective inj⟩
  have arc (x : Fin (n+1)) : (x,perm x)∈graphOf src dst S :=
    Finset.mem_image.mpr ⟨edge x,present x,Prod.ext (tail x) rfl⟩
  have each {x y : Fin (n+1)} (h : arcRelation src dst S x y) : perm x=y := by
    obtain ⟨e,he,rfl,rfl⟩ := h
    have eq := valid.2.1 (present (src e)) he (tail (src e))
    exact congrArg dst eq
  have reach {x y} (p : Relation.EqvGen (arcRelation src dst S) x y) : perm.SameCycle x y := by
    induction p with
    | rel x y h => rw [←each h]; exact (Equiv.Perm.SameCycle.refl perm x).apply_right
    | refl x => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  have cycle : perm.IsCycleOn ((Finset.univ : Finset (Fin (n+1))) : Set (Fin (n+1))) := by
    refine ⟨?_,fun {x} _ {y} _ => (reach (connected x)).symm.trans (reach (connected y))⟩
    simpa using perm.bijective.bijOn_univ
  let atStep (i : Fin (n+1)) := (perm^i.val) root
  have enumerate : Function.Surjective atStep := by
    intro x
    obtain ⟨i,hi,hx⟩ := cycle.exists_pow_eq (Finset.mem_univ root) (Finset.mem_univ x)
    refine ⟨⟨i,by simpa using hi⟩,hx⟩
  let order := Equiv.ofBijective atStep ⟨Finite.injective_iff_surjective.mpr enumerate,enumerate⟩
  refine ⟨order, ?_, ?_⟩
  · intro i
    have step : order i.succ=perm (order i.castSucc) := by
      change (perm^(i.val+1)) root=perm ((perm^i.val) root)
      rw [pow_succ']; rfl
    rw [step]; exact arc _
  · have back := cycle.pow_card_apply (Finset.mem_univ root)
    have step : perm (order (Fin.last n))=order 0 := by
      change perm ((perm^n) root)=(perm^0) root
      simpa [pow_succ',Equiv.Perm.mul_apply] using back
    rw [←step]; exact arc _
