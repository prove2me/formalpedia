-- Prove2me | solution 1 for BondVoting.Sybil.bondVote_properties
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:00:38.901998+00:00
-- url     : https://prove2.me/submissions/4021dcfb-89bf-40f0-8cfe-6bc27e42984c

import Mathlib
import Definitions.hex_ca.hex_52.Def_BondVoting_Sybil_Model

open BondVoting.Sybil

lemma bondVote_eq (r q t : ℝ) (ht : 0 < t) : bondVote r q t = q * Real.exp (r * t) := by
  simp only [bondVote, bondPrice, if_pos ht, Real.exp_neg, div_inv_eq_mul]

theorem solution (r T : ℝ) (hr : 0 < r) (hT : 0 < T) :
    ValuableCommitment (bondVote r) T ∧ NonIncreasingInfluence (bondVote r) T := by
  refine ⟨fun q hq t ht => ?_, fun q hq t ht => ?_⟩
  · refine ⟨q * (Real.exp (r * t) * (r * 1)), ?_, by positivity⟩
    have hd : HasDerivAt (fun s => q * Real.exp (r * s)) (q * (Real.exp (r * t) * (r * 1))) t :=
      (((hasDerivAt_id t).const_mul r).exp).const_mul q
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht.1] with s hs
    exact bondVote_eq r q s hs
  · refine ⟨fun _ => Real.exp (r * t), 0, ?_, Real.exp_pos _, hasDerivAt_const _ _, le_rfl⟩
    refine Filter.Eventually.of_forall fun x => ?_
    have h : (fun y => bondVote r y t) = fun y => y * Real.exp (r * t) :=
      funext fun y => bondVote_eq r y t ht.1
    rw [h]
    simpa using (hasDerivAt_id x).mul_const (Real.exp (r * t))
