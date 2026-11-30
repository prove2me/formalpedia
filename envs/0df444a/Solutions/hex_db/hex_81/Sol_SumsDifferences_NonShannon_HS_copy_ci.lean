-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_copy_ci
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:33.600735+00:00
-- url     : https://prove2.me/submissions/c4f2692a-d170-4d76-8476-c62813d36cd5

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_80.hex_0d.Thm_SumsDifferences_NonShannon_copyW_nonneg
public import Theorems.hex_ae.hex_8f.Thm_SumsDifferences_NonShannon_pushEntropy_copy_ci
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (v : Fin 5 → ι → G) :
    HS (copySet s (keyAB v)) (copyW s p (keyAB v)) (copyFam v) {0, 1, 2, 3, 4} + HS s p v {0, 1}
      = HS s p v {0, 1, 2, 3} + HS s p v {0, 1, 4} := by
  classical
  have key := pushEntropy_copy_ci hp (keyAB v) (fun i => (v 2 i, v 3 i)) (v 4)
  have hp' : ∀ q ∈ copySet s (keyAB v), 0 ≤ copyW s p (keyAB v) q := fun q hq => copyW_nonneg hp _ hq
  have e1 : pushEntropy (copySet s (keyAB v)) (copyW s p (keyAB v))
      (fun q => ((v 2 q.1, v 3 q.1), v 4 q.2, keyAB v q.1))
      = HS (copySet s (keyAB v)) (copyW s p (keyAB v)) (copyFam v) {0, 1, 2, 3, 4} := by
    refine pushEntropy_eq_of_comp hp'
      (fun x => fun j : Fin 5 => if j = 0 then x.2.2.1 else if j = 1 then x.2.2.2 else
        if j = 2 then x.1.1 else if j = 3 then x.1.2 else x.2.1)
      (fun f => ((f 2, f 3), f 4, (f 0, f 1))) ?_ ?_
    · intro q _; funext j; fin_cases j <;> simp [copyFam, keyAB]
    · intro q _; simp [copyFam, keyAB]
  have e2 : pushEntropy s p (fun i => ((v 2 i, v 3 i), keyAB v i)) = HS s p v {0, 1, 2, 3} := by
    refine pushEntropy_eq_of_comp hp
      (fun x => fun j : Fin 5 => if j = 0 then x.2.1 else if j = 1 then x.2.2 else
        if j = 2 then x.1.1 else if j = 3 then x.1.2 else 0)
      (fun f => ((f 2, f 3), (f 0, f 1))) ?_ ?_
    · intro i _; funext j; fin_cases j <;> simp [keyAB]
    · intro i _; simp [keyAB]
  have e3 : pushEntropy s p (fun i => (v 4 i, keyAB v i)) = HS s p v {0, 1, 4} := by
    refine pushEntropy_eq_of_comp hp
      (fun x => fun j : Fin 5 => if j = 0 then x.2.1 else if j = 1 then x.2.2 else
        if j = 4 then x.1 else 0)
      (fun f => (f 4, (f 0, f 1))) ?_ ?_
    · intro i _; funext j; fin_cases j <;> simp [keyAB]
    · intro i _; simp [keyAB]
  have e4 : pushEntropy s p (keyAB v) = HS s p v {0, 1} := by
    refine pushEntropy_eq_of_comp hp
      (fun x => fun j : Fin 5 => if j = 0 then x.1 else if j = 1 then x.2 else 0)
      (fun f => (f 0, f 1)) ?_ ?_
    · intro i _; funext j; fin_cases j <;> simp [keyAB]
    · intro i _; simp [keyAB]
  rw [e1, e2, e3, e4] at key
  exact key
end SumsDifferences.NonShannon
