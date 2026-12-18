-- Prove2me | solution 1 for EFXMultigraph.corollary_E_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:16.284287+00:00
-- url     : https://prove2.me/submissions/efdb3589-3d3d-436f-9a6f-54a5a2256a81

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Theorems.hex_45.hex_0d.Thm_EFXMultigraph_corollary_E_14

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r) :
    (∃ Y : Alloc n m, IsCompleteEFX I.v Y) ∨
    ((∀ i : Fin (d + 1), 1 ≤ i.val → i.val < d →
        I.v (q i) (U.b p (q i) ∪ Aset U X (q i)) ≤ I.v (q i) (U.a (q i) p) ∧
        U.b p (q i) ∪ Aset U X (q i) =
          U.b p (q i) ∪ (Finset.univ.filter fun u => u ≠ q i ∧ u ≠ p).biUnion (U.a (q i))) ∧
      (I.v (q (Fin.last d)) (U.b p (q (Fin.last d)) ∪ Aset U X (q (Fin.last d))) ≤
          I.v (q (Fin.last d)) (U.a (q (Fin.last d)) p) ∧
        U.b p (q (Fin.last d)) ∪ Aset U X (q (Fin.last d)) =
          U.b p (q (Fin.last d)) ∪
            (Finset.univ : Finset (Fin d)).biUnion (fun i => U.a (q (Fin.last d)) (q i.castSucc)) ∪
            (Finset.univ : Finset (Fin l)).biUnion (fun j => U.b (r j) (q (Fin.last d)))) ∧
      ∀ Xhat, UpdateDResult U X p (q (Fin.last d)) Xhat →
        (∀ j : Fin l, 1 ≤ j.val →
          I.v (r j) (U.b (q (Fin.last d)) (r j) ∪ Aset U Xhat (r j)) ≤
              I.v (r j) (U.a (r j) (q (Fin.last d))) ∧
            U.b (q (Fin.last d)) (r j) ∪ Aset U Xhat (r j) =
              U.b (q (Fin.last d)) (r j) ∪
                (Finset.univ.filter fun u => u ≠ r j ∧ u ≠ q (Fin.last d)).biUnion (U.a (r j))) ∧
        (I.v p (U.b (q (Fin.last d)) p ∪ Aset U Xhat p) ≤ I.v p (U.a p (q (Fin.last d))) ∧
          U.b (q (Fin.last d)) p ∪ Aset U Xhat p =
            U.b (q (Fin.last d)) p ∪ (Finset.univ : Finset (Fin l)).biUnion (fun j => U.a p (r j)) ∪
              (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) p))) := by
  left
  obtain ⟨A, p, hA⟩ := corollary_E_14
  exact ⟨_, (hA n m I U X hI hX).1⟩
