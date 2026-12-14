-- Prove2me | solution 1 for BBAbelianDecomp.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:31:17.683564+00:00
-- url     : https://prove2.me/submissions/ebc421e1-54cf-492c-9ec7-3d2ef82e6a83

import Mathlib
import Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension

open BBAbelianDecomp

namespace P2M_dd038a08

lemma range_evalHom {G ι : Type*} [AddCommGroup G] [Fintype ι] (e : ι → G) :
    (evalHom e).range = AddSubgroup.closure (Set.range e) := by
  apply le_antisymm
  · rintro x ⟨z, rfl⟩
    show ∑ i, z i • e i ∈ _
    exact AddSubgroup.sum_mem _
      (fun i _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _)
  · rw [AddSubgroup.closure_le]
    rintro x ⟨i, rfl⟩
    classical
    refine ⟨Pi.single i 1, ?_⟩
    show ∑ j, (Pi.single i 1 : ι → ℤ) j • e j = e i
    simp [Pi.single_apply]

lemma val_add_nsmul {G : Type*} [AddCommGroup G] {N : ℕ} (hN : 2 ≤ N) (y : G)
    (hy : addOrderOf y = N) (a c : ZMod N) :
    (a + c).val • y = a.val • y + c.val • y := by
  have : NeZero N := ⟨by omega⟩
  rw [ZMod.val_add, ← add_nsmul]
  calc ((a.val + c.val) % N) • y = ((a.val + c.val) % addOrderOf y) • y := by rw [hy]
    _ = (a.val + c.val) • y := mod_addOrderOf_nsmul y _

end P2M_dd038a08

theorem solution (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) (hG : Nat.card G ≤ 2 ^ n)
    (S : ExtSetup G) (hS : S.Valid) :
    {t | ((0 : S.Cyc), t) ∈ S.P} = (S.L : Set (S.Idx → ℤ)) ∧ S.L.FiniteIndex ∧
      S.L.index = Nat.card S.Phi.range ∧
      Nat.card S.Phi.range = Nat.card (AddSubgroup.closure (Set.range S.h ∪ Set.range S.w)) ∧
      Nat.card (AddSubgroup.closure (Set.range S.h ∪ Set.range S.w)) ≤ Nat.card G ∧
      Nat.card G ≤ 2 ^ n ∧
      ∃ Ψh : (S.Cyc × (S.Idx → ℤ)) →+ G, (∀ p, Ψh p = S.Psi p.1 p.2) ∧
        Nonempty ((S.Cyc × (S.Idx → ℤ)) ⧸ Ψh.ker ≃+ Ψh.range) ∧
        Finite ((S.Cyc × (S.Idx → ℤ)) ⧸ Ψh.ker) := by
  have hidx : S.L.index = Nat.card S.Phi.range := AddSubgroup.index_ker S.Phi
  have hr : S.Phi.range = AddSubgroup.closure (Set.range S.h ∪ Set.range S.w) := by
    rw [ExtSetup.Phi, P2M_dd038a08.range_evalHom, ExtSetup.evalSeq, Set.Sum.elim_range]
  let Ψh : (S.Cyc × (S.Idx → ℤ)) →+ G :=
    { toFun := fun p => S.Psi p.1 p.2
      map_zero' := by simp [ExtSetup.Psi]
      map_add' := by
        intro p q
        simp only [ExtSetup.Psi, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
        rw [Finset.sum_congr rfl (fun i _ =>
          P2M_dd038a08.val_add_nsmul (hS.1 i).1 (S.y i) (hS.1 i).2 (p.1 i) (q.1 i)),
          Finset.sum_add_distrib]
        abel }
  refine ⟨?_, ⟨?_⟩, hidx, by rw [hr], Nat.card_le_card_of_injective _ Subtype.coe_injective, hG,
    Ψh, fun p => rfl, ⟨QuotientAddGroup.quotientKerEquivRange Ψh⟩,
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange Ψh).symm.toEquiv⟩
  · ext t
    simp [ExtSetup.P, ExtSetup.Psi, ExtSetup.L, relLattice, ExtSetup.Phi]
  · rw [hidx]
    exact Nat.card_pos.ne'

