-- Prove2me | solution 1 for SSNonExt.remark_def_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:44:35.908051+00:00
-- url     : https://prove2.me/submissions/c7fb6c52-e1cc-4f95-ada0-7d3652dd6281

import Definitions.hex_9b.hex_35.Def_SSNonExt_TV
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

open SSNonExt

private theorem tv_map_le {X Y : Type*} [Fintype X] [Fintype Y] (P Q : PMF X) (f : X → Y) :
    TV (P.map f) (Q.map f) ≤ TV P Q := by
  classical
  have mass (R : PMF X) (y : Y) : ((R.map f) y).toReal =
      ∑ x ∈ Finset.univ.filter (fun x => f x = y), (R x).toReal := by
    rw [PMF.map_apply, tsum_fintype, ← Finset.sum_filter]
    simpa only [eq_comm] using ENNReal.toReal_sum (s := Finset.univ.filter (fun x => y = f x))
      (fun x _ => R.apply_ne_top x)
  unfold TV IsingLTL.BeliefProp.tvDist
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [mass, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ y, ∑ x ∈ Finset.univ.filter (fun x => f x = y), |(P x).toReal - (Q x).toReal| :=
      Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise Finset.univ f _

private theorem uniform_bit (n : ℕ) (i : Fin (n+1)) :
    (PMF.uniformOfFintype (Fin (n+1) → Bool)).map (fun x => x i) = PMF.uniformOfFintype Bool := by
  classical
  apply PMF.ext
  intro q
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hpi : (Fintype.piFinset (fun _ : Fin (n+1) => (Finset.univ : Finset Bool))).filter (fun x => x i = q)
      = Finset.univ.filter (fun x : Fin (n+1) → Bool => x i = q) := by
    ext x; simp [Fintype.mem_piFinset]
  have hcard : (Finset.univ.filter (fun x : Fin (n+1) → Bool => x i = q)).card = 2 ^ n := by
    rw [← hpi]
    simpa using Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset Bool) i (Finset.mem_univ q)
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype,
    PMF.toOuterMeasure_uniformOfFinset_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hcard, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, ENNReal.toReal_div, ENNReal.toReal_natCast,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Nat.cast_ofNat, ENNReal.toReal_ofNat]
  push_cast
  rw [pow_succ]
  field_simp

theorem solution {K : Type*} [Fintype K] (P : PMF K) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (Ext : K → Fin ℓ → Bool) :
    TV (P.map fun k => Ext k ⟨0, hℓ⟩) (PMF.uniformOfFintype Bool) ≤
      TV (P.map Ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) := by
  cases ℓ with
  | zero => omega
  | succ n =>
    have h := tv_map_le (P.map Ext) (PMF.uniformOfFintype (Fin (n+1) → Bool)) (fun x => x ⟨0, hℓ⟩)
    rwa [uniform_bit, PMF.map_comp] at h
