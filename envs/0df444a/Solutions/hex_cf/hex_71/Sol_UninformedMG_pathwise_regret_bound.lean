-- Prove2me | solution 1 for UninformedMG.pathwise_regret_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:32:45.114341+00:00
-- url     : https://prove2.me/submissions/a3a3e4b0-1bcb-487d-9848-55d896fcd582

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_9b.hex_7b.Def_UninformedMG_Run
import Definitions.hex_cb.hex_09.Def_UninformedMG_potQ
import Definitions.hex_12.hex_29.Def_UninformedMG_cDelta
import Theorems.hex_1f.hex_6b.Thm_UninformedMG_lemma_B_1
import Theorems.hex_03.hex_8a.Thm_UninformedMG_vdagger_rounding

section
namespace UninformedMG

open MeasureTheory

theorem chk_pathwise_regret_bound {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (I : Interaction G K Ω P)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / (2 * (G.numStates : ℝ)))
    (R : Run (grid G K) lam I) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (ω : Ω)
    (h30 : ∀ (v : (grid G K).C) (x : LPolicy G), IsLPolicy G x →
      ∑ k : Fin K, (value G (I.lpol k ω) (I.opol k ω) 0 (I.st k 0 ω) / (H : ℝ) -
          pairing (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) x) (R.g k ω)) ≤
        ((H : ℝ) * Real.log (Fintype.card (grid G K).C) + (G.numStates : ℝ) * Real.log A +
          (H : ℝ) * Real.log (2 / δ)) / lam + 2 * ((A : ℝ) + 1) * G.numStates * lam * K)
    (h31 : ∀ (v : (grid G K).C) (x : LPolicy G), IsLPolicy G x →
      ∑ k : Fin K, ∑ h : Fin H, R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
          ∑ a, x h (I.st k h.castSucc ω) a *
            (Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h
                (I.st k h.castSucc ω) v a -
              Ytab G (I.opol k ω) ((grid G K).val v) h (I.st k h.castSucc ω) a) ≤
        (Real.log (Fintype.card (grid G K).C) + (G.numStates : ℝ) * Real.log A + Real.log (2 / δ)) / lam) :
    enr G (fun k => I.lpol k ω) (fun k => I.opol k ω) (fun k => I.st k 0 ω) / (H : ℝ) ≤
      ((H : ℝ) - 1) / H + cDelta H G.numStates (Fintype.card (grid G K).C) A δ / lam +
        2 * ((A : ℝ) + 1) * G.numStates * lam * K := by
  have hHr : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hKr : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hH0 : 0 < H := by omega
  obtain ⟨hex, hrest⟩ := vdagger_rounding hH hK G (fun k => I.opol k ω)
    (fun k => I.opol_valid k ω)
  obtain ⟨μe, hμ, hmin⟩ := hex
  obtain ⟨⟨n, hn⟩, _, hres, hfirst⟩ := hrest μe hμ hmin
  set v : (grid G K).C := n with hv
  have hval : (grid G K).val v = vdagger G (fun k => I.opol k ω) μe := hn
  have hw0 : ∀ (k : Fin K), 0 < R.w k.castSucc ω v := fun k =>
    (lemma_B_1 hH hK G A hA I lam hlam0 hlam R ω k).1 k.castSucc v
  -- the pairing with the comparator
  have hpair : ∀ k : Fin K,
      pairing (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) μe) (R.g k ω) =
        ∑ h : Fin H, R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
          ∑ a, μe h (I.st k h.castSucc ω) a *
            (Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h
                (I.st k h.castSucc ω) v a - (grid G K).val v h.castSucc (I.st k h.castSucc ω)) := by
    intro k
    unfold pairing
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.sum_eq_single (I.st k h.castSucc ω)]
    · rw [Finset.sum_eq_single v]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hst : (I.traj k ω).st h.castSucc = I.st k h.castSucc ω := rfl
        simp only [cmpW, cmpPi, if_pos, one_mul, Run.g, gEst, hst, mul_one]
        ring
      · intro b _ hb
        simp [cmpW, hb]
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero (fun v' _ => Finset.sum_eq_zero (fun a _ => ?_))
      have hs' : ¬ (I.traj k ω).st h.castSucc = s := fun h => hs h.symm
      simp only [Run.g, gEst, if_neg hs', mul_zero, zero_div, zero_mul]
    · simp
  set i0 : Fin H := ⟨0, hH0⟩ with hi0
  set E : Fin K → ℝ := fun k =>
    empValue G (fun k => I.opol k ω) 0 (I.st k 0 ω) / (H : ℝ) with hE
  have hk : ∀ k : Fin K,
      pairing (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) μe) (R.g k ω) ≤
        (∑ h : Fin H, R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
          ∑ a, μe h (I.st k h.castSucc ω) a *
            (Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h
                (I.st k h.castSucc ω) v a -
              Ytab G (I.opol k ω) ((grid G K).val v) h (I.st k h.castSucc ω) a))
        + (E k + ((H : ℝ) - 1) / ((H : ℝ) * K)) := by
    intro k
    rw [hpair]
    have hsplit : ∀ h : Fin H, R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
          ∑ a, μe h (I.st k h.castSucc ω) a *
            (Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h
                (I.st k h.castSucc ω) v a - (grid G K).val v h.castSucc (I.st k h.castSucc ω))
        = R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
          (∑ a, μe h (I.st k h.castSucc ω) a *
            (Yhat (grid G K) lam (R.w k.castSucc ω) (R.pi k.castSucc ω) (R.q k ω) (I.traj k ω) h
                (I.st k h.castSucc ω) v a -
              Ytab G (I.opol k ω) ((grid G K).val v) h (I.st k h.castSucc ω) a))
          + R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
            ((∑ a, μe h (I.st k h.castSucc ω) a *
              Ytab G (I.opol k ω) ((grid G K).val v) h (I.st k h.castSucc ω) a)
              - (grid G K).val v h.castSucc (I.st k h.castSucc ω)) := by
      intro h
      rw [← mul_add]
      congr 1
      have h1 : (grid G K).val v h.castSucc (I.st k h.castSucc ω)
          = ∑ a, μe h (I.st k h.castSucc ω) a *
              (grid G K).val v h.castSucc (I.st k h.castSucc ω) := by
        rw [← Finset.sum_mul, (hμ h (I.st k h.castSucc ω)).2, one_mul]
      conv_rhs => arg 2; arg 2; rw [h1]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [Finset.sum_congr rfl (fun h _ => hsplit h), Finset.sum_add_distrib]
    gcongr
    have hb : ∀ h : Fin H, R.q k ω h (I.st k h.castSucc ω) v / R.w k.castSucc ω v *
            ((∑ a, μe h (I.st k h.castSucc ω) a *
              Ytab G (I.opol k ω) ((grid G K).val v) h (I.st k h.castSucc ω) a)
              - (grid G K).val v h.castSucc (I.st k h.castSucc ω))
          ≤ if h = i0 then E k + ((H : ℝ) - 1) / ((H : ℝ) * K) else 0 := by
      intro h
      split_ifs with h0
      · subst h0
        have h0v : i0.val = 0 := rfl
        have hq : R.q k ω i0 (I.st k i0.castSucc ω) = R.w k.castSucc ω :=
          (R.q_feasible k ω).2.1 i0 h0v _
        rw [hq, div_self (hw0 k).ne', one_mul, hval]
        have hz : vdagger G (fun k => I.opol k ω) μe i0.castSucc (I.st k i0.castSucc ω) = 0 := by
          unfold vdagger
          rw [Fin.reverseInduction_castSucc]
          exact if_pos h0v
        rw [hz, sub_zero]
        exact hfirst k i0 h0v (I.st k i0.castSucc ω)
      · have hpos : 0 < h.val := by
          rcases Nat.eq_zero_or_pos h.val with h' | h'
          · exact absurd (Fin.ext h') h0
          · exact h'
        refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg ?_ (hw0 k).le) ?_
        · exact ((R.q_feasible k ω).1 h _).1 v
        · rw [hval]
          have := hres k h (I.st k h.castSucc ω) hpos
          linarith
    refine le_trans (Finset.sum_le_sum (fun h _ => hb h)) (le_of_eq ?_)
    rw [Finset.sum_ite_eq' Finset.univ i0, if_pos (Finset.mem_univ _)]
  have h1 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hk k)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  have hconst : ∑ _k : Fin K, ((H : ℝ) - 1) / ((H : ℝ) * K) = ((H : ℝ) - 1) / H := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hconst] at h1
  have h2 := h30 v μe hμ
  rw [Finset.sum_sub_distrib] at h2
  have h3 := h31 v μe hμ
  have henr : enr G (fun k => I.lpol k ω) (fun k => I.opol k ω) (fun k => I.st k 0 ω) / (H : ℝ)
      = (∑ k : Fin K, value G (I.lpol k ω) (I.opol k ω) 0 (I.st k 0 ω) / (H : ℝ))
        - ∑ k, E k := by
    unfold enr
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by rw [hE]; ring)
  have hc : ((H : ℝ) * Real.log (Fintype.card (grid G K).C) + (G.numStates : ℝ) * Real.log A +
          (H : ℝ) * Real.log (2 / δ)) / lam
        + (Real.log (Fintype.card (grid G K).C) + (G.numStates : ℝ) * Real.log A +
          Real.log (2 / δ)) / lam
      = cDelta H G.numStates (Fintype.card (grid G K).C) A δ / lam := by
    unfold cDelta
    rw [← add_div]
    ring_nf
  rw [henr, ← hc]
  linarith

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_pathwise_regret_bound := @UninformedMG.chk_pathwise_regret_bound
