-- Prove2me | solution 1 for FactorialHypergraph.fq_unique_lift_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:28.999064+00:00
-- url     : https://prove2.me/submissions/a77877fb-fea1-4d17-9b66-6813562c6cf6

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_3d.hex_cc.Thm_FactorialHypergraph_not_dvd_deriv_of_dvd_fq

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p a i j : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (hji : j ≤ i) (hi : p ^ a ∣ fq i) (hj : p ^ a ∣ fq j) (hij : i ≡ j [MOD p]) :
    i ≡ j [MOD p ^ a] := by
  have hpi : p ∣ fq i := dvd_trans (dvd_pow_self p (by omega)) hi
  have hnd : ¬ p ∣ (i + j + 3) := by
    intro hd
    refine not_dvd_deriv_of_dvd_fq hp hp5 hpi ?_
    have hmod : i + j + 3 ≡ i + i + 3 [MOD p] :=
      Nat.ModEq.add_right 3 (Nat.ModEq.add_left i hij.symm)
    have h0 : i + i + 3 ≡ 0 [MOD p] := hmod.symm.trans ((Nat.modEq_zero_iff_dvd).mpr hd)
    have hdvd := (Nat.modEq_zero_iff_dvd).mp h0
    have he : 2 * i + 3 = i + i + 3 := by ring
    rw [he]
    exact hdvd
  have hfac : fq i - fq j = (i - j) * (i + j + 3) := by
    have h1 : fq i = fq j + (i - j) * (i + j + 3) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      simp only [fq]
      have hd : j + d - j = d := by omega
      rw [hd]; ring
    omega
  have hdvd : p ^ a ∣ (i - j) * (i + j + 3) := by
    rw [← hfac]; exact Nat.dvd_sub hi hj
  have hcop : Nat.Coprime (p ^ a) (i + j + 3) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
  have hres : p ^ a ∣ (i - j) := hcop.dvd_of_dvd_mul_right hdvd
  exact ((Nat.modEq_iff_dvd' hji).mpr hres).symm
end FactorialHypergraph
