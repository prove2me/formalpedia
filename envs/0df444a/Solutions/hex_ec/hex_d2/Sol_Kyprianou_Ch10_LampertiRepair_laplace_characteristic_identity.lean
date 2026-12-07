-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.laplace_characteristic_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:49:13.546204+00:00
-- url     : https://prove2.me/submissions/999010cf-3b4a-4b27-81a6-2f7cc043a198

import Theorems.hex_16.hex_09.Thm_Kyprianou_Ch10_LampertiRepair_right_characteristic_chain_rule
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution
    (F D : ℝ → ℝ → ℝ) (ψ y : ℝ → ℝ) (q T H : ℝ) (hT : 0 ≤ T) (hTH : T < H)
    (hy0 : y 0 = q)
    (hy : ∀ t ∈ Icc 0 H, 0 < y t ∧ HasDerivWithinAt y (-(ψ (y t))) (Icc 0 H) t)
    (htime : ∀ t ≥ 0, ∀ q > 0,
      HasDerivWithinAt (fun s => F s q) (-(ψ q * D t q)) (Ici t) t)
    (hLocal : ∀ t ≥ 0, ∀ q > 0, ∀ ε > (0 : ℝ),
      ∃ δ > (0 : ℝ), ∀ᶠ s in 𝓝[Ioi t] t,
        ∀ z : ℝ, ‖z-q‖ < δ → HasDerivAt (F s) (D s z) z ∧ ‖D s z - D t q‖ < ε)
    (hCont : ContinuousOn (fun s => F s (y (T-s))) (Icc 0 T)) :
    F T q = F 0 (y T) := by
  let p (s : ℝ) := y (T-s)
  have hc : ContinuousOn (fun s => F s (p s)) (Icc 0 T) := hCont
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => F s (p s)) 0 (Ici t) t := by
    have hMid : T-t ∈ Ioo 0 H := ⟨sub_pos.mpr ht.2,
      (sub_le_self T ht.1).trans_lt hTH⟩
    have hp : 0 < p t := (hy (T-t) (Ioo_subset_Icc_self hMid)).1
    have hYP := (hy (T-t) (Ioo_subset_Icc_self hMid)).2.hasDerivAt
      (Icc_mem_nhds hMid.1 hMid.2)
    have hIn : HasDerivAt (fun s : ℝ => T-s) (-1) t := by
      simpa only [zero_sub,Pi.sub_apply,id_eq] using (hasDerivAt_id' t).const_sub T
    have hP : HasDerivAt p (ψ (p t)) t := by
      have h := hYP.comp t hIn
      simpa only [Function.comp_def,p,neg_mul, mul_neg,mul_one,neg_neg] using h
    have h := Kyprianou.Ch10.LampertiRepair.right_characteristic_chain_rule F D p t (-(ψ (p t) * D t (p t))) (ψ (p t))
      (htime t ht.1 (p t) hp) hP.hasDerivWithinAt (hLocal t ht.1 (p t) hp)
    convert h using 1 <;> ring
  have h := constant_of_has_deriv_right_zero hc hd T ⟨hT,le_rfl⟩
  simpa only [p,sub_self,hy0,sub_zero] using h
