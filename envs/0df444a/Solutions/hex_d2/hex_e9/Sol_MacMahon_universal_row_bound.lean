-- Prove2me | solution 1 for MacMahon.universal_row_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:38:44.428894+00:00
-- url     : https://prove2.me/submissions/8aaf70ae-eab7-498f-8ef8-8b53313c2507

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Theorems.hex_b0.hex_e3.Thm_MacMahon_universal_pair_bound
public import Theorems.hex_f1.hex_74.Thm_MacMahon_total_cols

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a) (h : Universal a)
    (i : Label) : 3 * row a i + 40 ≤ 4 * total a := by
  have hp := universal_pair_bound a hz h i
  have ht := total_cols a
  have hr : row a i = ∑ j, a (i,j) := rfl
  have hc : col a i = ∑ j, a (j,i) := rfl
  have hd := hz i
  fin_cases i <;> (dsimp only at *; have s3 : (Fin.succ 2 : Label) = 3 := rfl; have s4 : ((Fin.succ 2).succ : Label) = 4 := rfl; have s5 : ((Fin.succ 2).succ.succ : Label) = 5 := rfl; have h0 : ∀ h, (⟨0, h⟩ : Label) = 0 := fun _ => rfl; have h1 : ∀ h, (⟨1, h⟩ : Label) = 1 := fun _ => rfl; have h2 : ∀ h, (⟨2, h⟩ : Label) = 2 := fun _ => rfl; have h3 : ∀ h, (⟨3, h⟩ : Label) = 3 := fun _ => rfl; have h4 : ∀ h, (⟨4, h⟩ : Label) = 4 := fun _ => rfl; have h5 : ∀ h, (⟨5, h⟩ : Label) = 5 := fun _ => rfl; simp only [h0, h1, h2, h3, h4, h5] at *; norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ] at *; simp only [s3, s4, s5] at *; norm_num [Fin.ext_iff, Fin.val_succ] at *; omega)
end MacMahon
