-- Prove2me | solution 1 for MoserTardos.Inst.sum_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:05:44.66704+00:00
-- url     : https://prove2.me/submissions/204251f1-6de1-4b88-a087-15c908e23a7d

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Theorems.hex_c2.hex_3d.Thm_MoserTardos_Inst_sum_weight_zero
public import Theorems.hex_8b.hex_a4.Thm_MoserTardos_Inst_sum_weight_succ
public import Theorems.hex_fe.hex_27.Thm_MoserTardos_Inst_weight_nonneg
public import Theorems.hex_db.hex_9f.Thm_MoserTardos_Inst_not_mem_nbr_self

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution {p x : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, p j ≤ x j * ∏ k ∈ I.nbr j, (1 - x k)) :
    ∀ (d : ℕ) (j : Fin n), ∑ τ : I.Tr d j, I.weight p d j τ ≤ x j / (1 - x j)
  | 0, j => by
    rw [sum_weight_zero]
    exact div_nonneg (hx0 j) (by linarith [hx1 j])
  | d + 1, j => by
    rw [sum_weight_succ]
    have h1 : ∀ k : I.nbrIncl j, 1 + ∑ σ : I.Tr d k, I.weight p d k σ ≤ 1 / (1 - x k) := by
      intro k
      have := solution hp hx0 hx1 hlll d k
      have hk : 0 < 1 - x k := by linarith [hx1 k]
      calc 1 + ∑ σ : I.Tr d k, I.weight p d k σ ≤ 1 + x k / (1 - x k) := by linarith
        _ = 1 / (1 - x k) := by field_simp; ring
    have h0 : ∀ k : I.nbrIncl j, 0 ≤ 1 + ∑ σ : I.Tr d k, I.weight p d k σ := fun k =>
      add_nonneg zero_le_one (Finset.sum_nonneg fun σ _ => I.weight_nonneg hp d k σ)
    have hprod : ∏ k : I.nbrIncl j, (1 + ∑ σ : I.Tr d k, I.weight p d k σ) ≤
        ∏ k : I.nbrIncl j, (1 / (1 - x k)) :=
      Finset.prod_le_prod (fun k _ => h0 k) (fun k _ => h1 k)
    have hsplit : ∏ k : I.nbrIncl j, (1 / (1 - x k)) =
        (1 / (1 - x j)) * ∏ k ∈ I.nbr j, (1 / (1 - x k)) := by
      rw [Finset.prod_coe_sort (I.nbrIncl j) (fun k => 1 / (1 - x k)), nbrIncl,
        Finset.prod_insert (I.not_mem_nbr_self j)]
    have hpos : ∀ k, 0 < 1 - x k := fun k => by linarith [hx1 k]
    calc p j * ∏ k : I.nbrIncl j, (1 + ∑ σ : I.Tr d k, I.weight p d k σ)
        ≤ p j * ∏ k : I.nbrIncl j, (1 / (1 - x k)) :=
          mul_le_mul_of_nonneg_left hprod (hp j)
      _ ≤ (x j * ∏ k ∈ I.nbr j, (1 - x k)) * ∏ k : I.nbrIncl j, (1 / (1 - x k)) :=
          mul_le_mul_of_nonneg_right (hlll j)
            (Finset.prod_nonneg fun k _ => le_of_lt (one_div_pos.2 (hpos k)))
      _ = x j / (1 - x j) := by
          have hprod1 : (∏ k ∈ I.nbr j, (1 - x k)) * ∏ k ∈ I.nbr j, (1 / (1 - x k)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun k _ => mul_one_div_cancel (ne_of_gt (hpos k))
          rw [hsplit]
          calc (x j * ∏ k ∈ I.nbr j, (1 - x k)) * (1 / (1 - x j) * ∏ k ∈ I.nbr j, (1 / (1 - x k)))
              = x j * (1 / (1 - x j)) *
                  ((∏ k ∈ I.nbr j, (1 - x k)) * ∏ k ∈ I.nbr j, (1 / (1 - x k))) := by ring
            _ = x j / (1 - x j) := by rw [hprod1]; ring
end MoserTardos.Inst
