-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_6_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:29:23.824054+00:00
-- url     : https://prove2.me/submissions/008a5377-c218-4edb-99cb-3e59da9346eb

import Theorems.hex_19.hex_48.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_9
import Theorems.hex_e1.hex_c6.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_none
import Theorems.hex_f3.hex_04.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lookW_bound
import Definitions.hex_f1.hex_49.Def_NetworkEquilibriumCLS_LinearNash_DissK1YZa
import Definitions.hex_98.hex_e8.Def_NetworkEquilibriumCLS_LinearNash_DissK1YZb
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

namespace K1C

theorem lookW_S7 (D : NorCkt) (hW : D.WF) (κ k t : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) (ht : t ≤ 3) :
    (dissNet D).lookW (v7 D κ k t) = 0 := by
  by_contra h
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rcases (lookW_bound D hW).2.2.2.2 _ h with h1 | ⟨κ', hκ', ⟨k', -, hk', h2 | h2⟩ | ⟨j, hj, h2⟩ | ⟨i, -, hi, h2 | h2⟩⟩
  all_goals (first | (simp only [v7, base] at h1; omega) |
    (simp only [vx, vy, vg, v7, base, blkSize] at h2; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
      rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp at h2 <;> omega))

theorem s7_mem (D : NorCkt) (hn : 1 ≤ D.n) : 2 * s7 D < s6 D := by
  have hm : (vd 0, v7 D 0 1 1, 4 ^ 1) ∈ e7 D := by
    simp only [e7, List.mem_flatMap, List.mem_range]
    exact ⟨0, by simp, 0, by omega, by simp⟩
  have h1 : 4 ≤ relTot (e7 D) := by
    unfold relTot
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : ℕ × ℕ × ℕ => e.2.2) hm)
    simpa using this
  have h2 : 4 * s7 D ≤ s7 D * relTot (e7 D) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
  unfold s6
  omega

theorem nb_dhat (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (dissNet D).coreNbr (v7 D κ k 0) = [(vd κ, s6 D * 4 ^ k), (v7 D κ k 2, s7 D * 2)] := by
  rw [coreNbr_S7 D hW _ (not_Reg_v7 D κ k 0 hκ hk hkn (by norm_num)) (by simp only [v7, base]; omega),
    e6_dhat D κ k hκ hk hkn, e7_own D hW κ k 0 hκ hk hkn (by norm_num), blk7_s0 D hW κ k hκ hk hkn]
  rfl

theorem nb_S7 (D : NorCkt) (hW : D.WF) (κ k s : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) (hs : 1 ≤ s)
    (hs3 : s ≤ 3) :
    (dissNet D).coreNbr (v7 D κ k s) = ((blk7 D κ k).filterMap (cf (v7 D κ k s))).map (fun p => (p.1, s7 D * p.2)) := by
  rw [coreNbr_S7 D hW _ (not_Reg_v7 D κ k s hκ hk hkn (by omega)) (by simp only [v7, base]; omega),
    e6_nil D κ k s hκ hk hkn hs (by omega), e7_own D hW κ k s hκ hk hkn hs3]
  rfl

theorem robust_at (D : NorCkt) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (v : ℕ) (hv : 6 ≤ v)
    (hvV : v < nV D) :
    (((dissNet D).coreNbr v).filter (fun e => c e.1 == c v) |>.map (fun e => e.2)).sum +
      ((((dissNet D).biasNbr c v).filter (fun t => t.1 != c v)).map (fun t => t.2)).sum ≤
    ((((dissNet D).coreNbr v).filter (fun e => c e.1 != c v)).map (fun e => e.2)).sum +
      ((((dissNet D).biasNbr c v).filter (fun t => t.1 == c v)).map (fun t => t.2)).sum + (dissNet D).lookW v :=
  hc.2 v (by omega) hvV

theorem v7_lt (D : NorCkt) (κ k t : ℕ) (hκ : κ < 2) (hkn : k ≤ D.n) (ht : t ≤ 4) (hk : 1 ≤ k) :
    v7 D κ k t < nV D := by
  simp only [v7, base, nV, blkSize]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem claim447 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ k : ℕ) (hκ : κ < 2)
    (hk : 1 ≤ k) (hkn : k ≤ D.n) : c (v7 D κ k 0) ≠ c (vd κ) := by
  have h := robust_at D c hc _ (by simp only [v7, base]; omega) (v7_lt D κ k 0 hκ hkn (by norm_num) hk)
  rw [nb_dhat D hW κ k hκ hk hkn, ((bias_none D hW c hc.1) κ hκ).2 k hk hkn 0 (by norm_num),
    lookW_S7 D hW κ k 0 hκ hk hkn (by norm_num)] at h
  have h2 := s7_mem D (by omega)
  have h3 : s6 D ≤ s6 D * 4 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
  intro heq
  rw [heq] at h
  simp only [List.filter_cons, List.filter_nil, beq_self_eq_true, bne_self_eq_false] at h
  revert h
  cases c (v7 D κ k 2) <;> cases c (vd κ) <;> simp <;> omega


theorem nb_th1 (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (dissNet D).coreNbr (v7 D κ k 1) = [(vd κ, s7 D * 4 ^ k), (1, s7 D * 4 ^ k),
      (vg D κ (2 * D.m + k) 0, s7 D * 1), (v7 D κ k 3, s7 D * 2)] := by
  rw [nb_S7 D hW κ k 1 hκ hk hkn le_rfl (by norm_num), blk7_s1 D hW κ k hκ hk hkn]; rfl

theorem nb_th2 (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (dissNet D).coreNbr (v7 D κ k 2) = [(vg D κ (2 * D.m + D.n + k) 0, s7 D * 1), (v7 D κ k 3, s7 D * 2),
      (v7 D κ k 0, s7 D * 2), (0, s7 D * 2)] := by
  rw [nb_S7 D hW κ k 2 hκ hk hkn (by norm_num) (by norm_num), blk7_s2 D hW κ k hκ hk hkn]; rfl

theorem nb_eta (D : NorCkt) (hW : D.WF) (κ k : ℕ) (hκ : κ < 2) (hk : 1 ≤ k) (hkn : k ≤ D.n) :
    (dissNet D).coreNbr (v7 D κ k 3) = [(v7 D κ k 1, s7 D * 2), (vg D κ (2 * D.m + k) 0, s7 D * 1),
      (vg D κ (2 * D.m + D.n + k) 0, s7 D * 1), (v7 D κ k 2, s7 D * 2), (v7 D (1 - κ) k 4, s7 D * 1)] := by
  rw [nb_S7 D hW κ k 3 hκ hk hkn (by norm_num) le_rfl, blk7_s3 D hW κ k hκ hk hkn]; rfl

theorem c1_eq (c : ℕ → Bool) (h01 : c 0 ≠ c 1) : c 1 = !c 0 := by
  revert h01; cases c 0 <;> cases c 1 <;> simp

theorem four_le (D : NorCkt) (k : ℕ) (hk : 1 ≤ k) : 4 * s7 D ≤ s7 D * 4 ^ k := by
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk)

set_option maxHeartbeats 2000000 in
theorem L446_th1 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ k : ℕ) (hκ : κ < 2)
    (hk : 1 ≤ k) (hkn : k ≤ D.n) (hd : c (vd κ) = c 0) : c (v7 D κ k 1) ≠ c (v7 D κ k 3) := by
  have h1 := c1_eq c hc.1
  have hs7 : 0 < s7 D := by unfold s7; omega
  have H := robust_at D c hc (v7 D κ k 1) (by simp only [v7, base]; omega) (v7_lt D κ k 1 hκ hkn (by omega) hk)
  rw [nb_th1 D hW κ k hκ hk hkn, ((bias_none D hW c hc.1) κ hκ).2 k hk hkn 1 (by norm_num),
    lookW_S7 D hW κ k 1 hκ hk hkn (by norm_num)] at H
  simp only [List.filter_cons, List.filter_nil, hd, h1] at H
  generalize s7 D * 4 ^ k = A at H
  intro he; rw [he] at H; revert H
  cases c 0 <;> cases c (v7 D κ k 3) <;> cases c (vg D κ (2 * D.m + k) 0) <;> simp <;> omega

set_option maxHeartbeats 2000000 in
theorem L446_th2 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ k : ℕ) (hκ : κ < 2)
    (hk : 1 ≤ k) (hkn : k ≤ D.n) (hd : c (vd κ) = c 0) : c (v7 D κ k 2) ≠ c (v7 D κ k 3) := by
  have h1 := c1_eq c hc.1
  have hs7 : 0 < s7 D := by unfold s7; omega
  have h447 := claim447 D hW c hc κ k hκ hk hkn
  rw [hd] at h447
  have hdh : c (v7 D κ k 0) = !c 0 := by revert h447; cases c 0 <;> cases c (v7 D κ k 0) <;> simp
  have H := robust_at D c hc (v7 D κ k 2) (by simp only [v7, base]; omega) (v7_lt D κ k 2 hκ hkn (by omega) hk)
  rw [nb_th2 D hW κ k hκ hk hkn, ((bias_none D hW c hc.1) κ hκ).2 k hk hkn 2 (by norm_num),
    lookW_S7 D hW κ k 2 hκ hk hkn (by norm_num)] at H
  simp only [List.filter_cons, List.filter_nil, hdh] at H
  intro he; rw [he] at H; revert H
  cases c 0 <;> cases c (v7 D κ k 3) <;> cases c (vg D κ (2 * D.m + D.n + k) 0) <;> simp <;> omega

set_option maxHeartbeats 2000000 in
theorem L446_eta (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ k : ℕ) (hκ : κ < 2)
    (hk : 1 ≤ k) (hkn : k ≤ D.n) (hd : c (vd κ) ≠ c 0)
    (hw : c (vg D κ (2 * D.m + k) 0) = c (vg D κ (2 * D.m + D.n + k) 0)) :
    c (vg D κ (2 * D.m + k) 0) ≠ c (v7 D κ k 3) := by
  have h1 := c1_eq c hc.1
  have hs7 : 0 < s7 D := by unfold s7; omega
  have hd' : c (vd κ) = !c 0 := by revert hd; cases c 0 <;> cases c (vd κ) <;> simp
  have h447 := claim447 D hW c hc κ k hκ hk hkn
  rw [hd'] at h447
  have hdh : c (v7 D κ k 0) = c 0 := by revert h447; cases c 0 <;> cases c (v7 D κ k 0) <;> simp
  have hA := four_le D k hk
  have hb := (bias_none D hW c hc.1) κ hκ
  have H1 := robust_at D c hc (v7 D κ k 1) (by simp only [v7, base]; omega) (v7_lt D κ k 1 hκ hkn (by omega) hk)
  rw [nb_th1 D hW κ k hκ hk hkn, hb.2 k hk hkn 1 (by norm_num), lookW_S7 D hW κ k 1 hκ hk hkn (by norm_num)] at H1
  simp only [List.filter_cons, List.filter_nil, hd', h1] at H1
  have ht1 : c (v7 D κ k 1) = c 0 := by
    revert H1; generalize s7 D * 4 ^ k = A at hA
    cases c 0 <;> cases c (v7 D κ k 1) <;> cases c (v7 D κ k 3) <;> cases c (vg D κ (2 * D.m + k) 0) <;>
      simp <;> omega
  have H2 := robust_at D c hc (v7 D κ k 2) (by simp only [v7, base]; omega) (v7_lt D κ k 2 hκ hkn (by omega) hk)
  rw [nb_th2 D hW κ k hκ hk hkn, hb.2 k hk hkn 2 (by norm_num), lookW_S7 D hW κ k 2 hκ hk hkn (by norm_num)] at H2
  simp only [List.filter_cons, List.filter_nil, hdh] at H2
  have ht2 : c (v7 D κ k 2) = !c 0 := by
    revert H2
    cases c 0 <;> cases c (v7 D κ k 2) <;> cases c (v7 D κ k 3) <;> cases c (vg D κ (2 * D.m + D.n + k) 0) <;>
      simp <;> omega
  have H3 := robust_at D c hc (v7 D κ k 3) (by simp only [v7, base]; omega) (v7_lt D κ k 3 hκ hkn (by omega) hk)
  rw [nb_eta D hW κ k hκ hk hkn, hb.2 k hk hkn 3 (by norm_num), lookW_S7 D hW κ k 3 hκ hk hkn le_rfl] at H3
  simp only [List.filter_cons, List.filter_nil, ht1, ht2, ← hw] at H3
  intro he; rw [← he] at H3; revert H3
  cases c 0 <;> cases c (vg D κ (2 * D.m + k) 0) <;> cases c (v7 D (1 - κ) k 4) <;> simp <;> omega

end K1C

namespace K1C

theorem tot_ge (g : Gadget) : g.outs.length * g.scale ≤ g.tot := by
  unfold Gadget.tot Gadget.edgesAt
  simp only [List.map_append, List.sum_append, List.map_map]
  have : (List.map ((fun e : ℕ × ℕ × ℕ => e.2.2) ∘ fun rv : ℕ × ℕ => (0 + (rv.1 - g.inputs.length), rv.2, g.scale))
      g.outs).sum = g.outs.length * g.scale := by
    simp [Function.comp_def, List.sum_replicate]
  omega

theorem b9_lt (D : NorCkt) : 2 * b9 D < s34 D := by
  have h1 : 1 ≤ gTot [gad9 D 0, gad9 D 1] := by
    have := tot_ge (gad9 D 0)
    have hl : (gad9 D 0).outs.length = 2 * (2 * D.N + 2) := by simp [gad9]; ring
    have hs : (gad9 D 0).scale = 1 := rfl
    simp only [gTot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hl, hs] at this
    omega
  have h2 : b9 D ≤ lightG D := by
    unfold lightG
    have := Nat.le_mul_of_pos_right (b9 D) h1
    omega
  unfold s34
  omega

theorem core_le (D : NorCkt) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (v : ℕ) (hv : 6 ≤ v)
    (hvV : v < nV D) (t : Bool) (b : ℕ) (hb : (dissNet D).biasNbr c v = [(t, b)]) (hl : (dissNet D).lookW v ≤ b) :
    (((dissNet D).coreNbr v).filter (fun e => c e.1 == c v) |>.map (fun e => e.2)).sum ≤
    ((((dissNet D).coreNbr v).filter (fun e => c e.1 != c v)).map (fun e => e.2)).sum + 2 * b := by
  have h := robust_at D c hc v hv hvV
  rw [hb] at h
  simp only [List.filter_cons, List.filter_nil] at h
  revert h
  cases (t != c v) <;> cases (t == c v) <;> simp <;> omega

theorem vy_lt (D : NorCkt) (κ j : ℕ) (hκ : κ < 2) (hj : j ≤ 2 * D.N + 1) : 6 ≤ vy D κ j ∧ vy D κ j < nV D := by
  simp only [vy, base, nV, blkSize]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem vz_lt (D : NorCkt) (κ j : ℕ) (hκ : κ < 2) (hj : j ≤ 2 * D.N + 1) : 6 ≤ vz D κ j ∧ vz D κ j < nV D := by
  simp only [vz, base, nV, blkSize]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> simp <;> omega

theorem core_y (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ j : ℕ) (hκ : κ < 2)
    (hj : j ≤ 2 * D.N + 1) :
    (((dissNet D).coreNbr (vy D κ j)).filter (fun e => c e.1 == c (vy D κ j)) |>.map (fun e => e.2)).sum ≤
    ((((dissNet D).coreNbr (vy D κ j)).filter (fun e => c e.1 != c (vy D κ j))).map (fun e => e.2)).sum +
      2 * b9 D := by
  obtain ⟨h1, h2⟩ := vy_lt D κ j hκ hj
  exact core_le D c hc _ h1 h2 _ _ (((bias_9 D hW c hc.1) κ hκ j hj).1)
    (le_of_lt ((lookW_bound D hW).2.2.1 κ hκ j hj))

theorem lookW_z (D : NorCkt) (hW : D.WF) (κ j : ℕ) (hκ : κ < 2) (hj : j ≤ 2 * D.N + 1) :
    (dissNet D).lookW (vz D κ j) = 0 := by
  by_contra h
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rcases (lookW_bound D hW).2.2.2.2 _ h with h1 | ⟨κ', hκ', ⟨k', hk1, hk', h2 | h2⟩ | ⟨j', hj', h2⟩ | ⟨i, hi1, hi, h2 | h2⟩⟩
  all_goals (first | (simp only [vz, base] at h1; omega) |
    (simp only [vx, vy, vz, vg, v7, base, blkSize] at h2; rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;>
      rcases (by omega : κ' = 0 ∨ κ' = 1) with rfl | rfl <;> simp at h2 <;> omega))

theorem core_z (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ j : ℕ) (hκ : κ < 2)
    (hj : j ≤ 2 * D.N + 1) :
    (((dissNet D).coreNbr (vz D κ j)).filter (fun e => c e.1 == c (vz D κ j)) |>.map (fun e => e.2)).sum ≤
    ((((dissNet D).coreNbr (vz D κ j)).filter (fun e => c e.1 != c (vz D κ j))).map (fun e => e.2)).sum +
      2 * b9 D := by
  obtain ⟨h1, h2⟩ := vz_lt D κ j hκ hj
  exact core_le D c hc _ h1 h2 _ _ (((bias_9 D hW c hc.1) κ hκ j hj).2) (by rw [lookW_z D hW κ j hκ hj]; omega)

end K1C

namespace K1C

set_option maxHeartbeats 4000000 in
theorem A_0 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ)  (hκ : κ < 2)
    (hz : c (vz D κ 1) = c 0) : c (vy D κ 0) ≠ c 0 := by
  have H := core_y D hW c hc κ (0) hκ (by omega)
  rw [nb_Y0 D hW κ hκ] at H
  have hb := b9_lt D
  have h1 := c1_eq c hc.1

  intro hy
  try simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Nat.mul_add] at H
  rw [hy] at H
  try simp only [hz, h1] at H

  revert H
  cases c 0 <;> cases c (vz D κ 0) <;> cases c (vd κ) <;> simp <;> omega

set_option maxHeartbeats 4000000 in
theorem A_1 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hN1 : 1 ≤ D.N) (hκ : κ < 2)
    (hz : c (vz D κ 2) = c 0) : c (vy D κ 1) ≠ c 0 := by
  have H := core_y D hW c hc κ (1) hκ (by omega)
  rw [nb_Y1 D hW κ hN1 hκ] at H
  have hb := b9_lt D
  have h1 := c1_eq c hc.1

  intro hy
  try simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Nat.mul_add] at H
  rw [hy] at H
  try simp only [hz, h1] at H

  revert H
  cases c 0 <;> cases c (vz D κ 1) <;> simp <;> omega

set_option maxHeartbeats 4000000 in
theorem A_even (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) (hκ : κ < 2)
    (hz : c (vz D κ (2 * i + 1)) = c 0) : c (vy D κ (2 * i)) ≠ c 0 := by
  have H := core_y D hW c hc κ (2 * i) hκ (by omega)
  rw [nb_Yeven D hW κ i hi hiN hκ] at H
  have hb := b9_lt D
  have h1 := c1_eq c hc.1
  have hp : s34 D * 2 ^ (4 * i + 4) = 2 * (s34 D * 2 ^ (4 * i + 3)) := by rw [pow_succ]; ring
  have hq : s34 D ≤ s34 D * 2 ^ (4 * i + 3) := Nat.le_mul_of_pos_right _ (by positivity)
  intro hy
  try simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Nat.mul_add] at H
  rw [hy] at H
  try simp only [hz, h1] at H
  generalize s34 D * 2 ^ (4 * i + 4) = G0 at *
  generalize s34 D * 2 ^ (4 * i + 3) = G1 at *
  generalize s34 D * 2 ^ (12 * i) = G2 at *
  revert H
  cases c 0 <;> cases c (vg D κ i 8) <;> cases c (vz D κ (2 * i)) <;> simp <;> omega

set_option maxHeartbeats 4000000 in
theorem A_odd (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (i : ℕ) (hi : 1 ≤ i) (hiN : i + 1 ≤ D.N) (hκ : κ < 2)
    (hz : c (vz D κ (2 * (i + 1))) = c 0) : c (vy D κ (2 * i + 1)) ≠ c 0 := by
  have H := core_y D hW c hc κ (2 * i + 1) hκ (by omega)
  rw [nb_Yodd D hW κ i hi hiN hκ] at H
  have hb := b9_lt D
  have h1 := c1_eq c hc.1
  have hp : s34 D * 2 ^ (4 * (i + 1) + 2) = 2 * (s34 D * 2 ^ (4 * i + 5)) := by rw [show 4 * (i + 1) + 2 = (4 * i + 5) + 1 by ring, pow_succ]; ring
  have hq : s34 D ≤ s34 D * 2 ^ (4 * i + 5) := Nat.le_mul_of_pos_right _ (by positivity)
  intro hy
  try simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Nat.mul_add] at H
  rw [hy] at H
  have hz2 : c (vz D κ (2 * i + 2)) = c 0 := by rw [show 2 * i + 2 = 2 * (i + 1) by ring]; exact hz
  try simp only [hz, hz2, h1] at H
  generalize s34 D * 2 ^ (4 * (i + 1) + 2) = G0 at *
  generalize s34 D * 2 ^ (4 * i + 5) = G1 at *
  revert H
  cases c 0 <;> cases c (vz D κ (2 * i + 1)) <;> simp <;> omega

set_option maxHeartbeats 4000000 in
theorem B_0 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ)  (hκ : κ < 2)
    (hz : c (vy D κ 0) ≠ c 0) : c (vz D κ 0) ≠ c 0 → False := by
  have H := core_z D hW c hc κ (0) hκ (by omega)
  rw [nb_Z0 D hW κ hκ] at H
  have hb := b9_lt D
  have h1 := c1_eq c hc.1

  intro hy
  have hy' : c (vz D κ 0) = !c 0 := by revert hy; cases c 0 <;> cases c (vz D κ 0) <;> simp
  have hz' : c (vy D κ 0) = !c 0 := by revert hz; cases c 0 <;> cases c (vy D κ 0) <;> simp
  try simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Nat.mul_add] at H
  rw [hy'] at H
  try simp only [hz', h1] at H

  revert H
  cases c 0 <;> cases c (vy D κ 0) <;> cases c (vd (1 - κ)) <;> simp <;> omega

set_option maxHeartbeats 4000000 in
theorem B_1 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ)  (hκ : κ < 2)
    (hz : c (vy D κ 1) ≠ c 0) : c (vz D κ 1) ≠ c 0 → False := by
  have H := core_z D hW c hc κ (1) hκ (by omega)
  rw [nb_Z1 D hW κ hκ] at H
  have hb := b9_lt D
  have h1 := c1_eq c hc.1

  intro hy
  have hy' : c (vz D κ 1) = !c 0 := by revert hy; cases c 0 <;> cases c (vz D κ 1) <;> simp
  have hz' : c (vy D κ 1) = !c 0 := by revert hz; cases c 0 <;> cases c (vy D κ 1) <;> simp
  try simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Nat.mul_add] at H
  rw [hy'] at H
  try simp only [hz', h1] at H

  revert H
  cases c 0 <;> cases c (vy D κ 1) <;> cases c (vy D κ 0) <;> simp <;> omega

set_option maxHeartbeats 4000000 in
theorem B_even (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) (hκ : κ < 2)
    (hz : c (vy D κ (2 * i)) ≠ c 0) : c (vz D κ (2 * i)) ≠ c 0 → False := by
  have H := core_z D hW c hc κ (2 * i) hκ (by omega)
  rw [nb_Zeven D hW κ i hi hiN hκ] at H
  have hb := b9_lt D
  have h1 := c1_eq c hc.1
  have hq : s34 D ≤ s34 D * 2 ^ (4 * i + 3) := Nat.le_mul_of_pos_right _ (by positivity)
  intro hy
  have hy' : c (vz D κ (2 * i)) = !c 0 := by revert hy; cases c 0 <;> cases c (vz D κ (2 * i)) <;> simp
  have hz' : c (vy D κ (2 * i)) = !c 0 := by revert hz; cases c 0 <;> cases c (vy D κ (2 * i)) <;> simp
  try simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Nat.mul_add] at H
  rw [hy'] at H
  try simp only [hz', h1] at H
  generalize s34 D * 2 ^ (12 * i - 2) = G0 at *
  generalize s34 D * 2 ^ (4 * i + 3) = G1 at *
  generalize s34 D * 2 ^ (4 * i + 2) = G2 at *
  revert H
  cases c 0 <;> cases c (vy D κ (2 * i)) <;> cases c (vg D κ i 7) <;> cases c (vy D κ (2 * i - 1)) <;> simp <;> omega

set_option maxHeartbeats 4000000 in
theorem B_odd (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) (hκ : κ < 2)
    (hz : c (vy D κ (2 * i + 1)) ≠ c 0) : c (vz D κ (2 * i + 1)) ≠ c 0 → False := by
  have H := core_z D hW c hc κ (2 * i + 1) hκ (by omega)
  rw [nb_Zodd D hW κ i hi hiN hκ] at H
  have hb := b9_lt D
  have h1 := c1_eq c hc.1
  have hq : s34 D ≤ s34 D * 2 ^ (4 * i + 5) := Nat.le_mul_of_pos_right _ (by positivity)
  intro hy
  have hy' : c (vz D κ (2 * i + 1)) = !c 0 := by revert hy; cases c 0 <;> cases c (vz D κ (2 * i + 1)) <;> simp
  have hz' : c (vy D κ (2 * i + 1)) = !c 0 := by revert hz; cases c 0 <;> cases c (vy D κ (2 * i + 1)) <;> simp
  try simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Nat.mul_add] at H
  rw [hy'] at H
  try simp only [hz', h1] at H
  generalize s34 D * 2 ^ (12 * i + 6) = G0 at *
  generalize s34 D * 2 ^ (4 * i + 5) = G1 at *
  generalize s34 D * 2 ^ (4 * i + 4) = G2 at *
  revert H
  cases c 0 <;> cases c (vy D κ (2 * i + 1)) <;> cases c (vg D κ i 6) <;> cases c (vy D κ (2 * i)) <;> simp <;> omega

end K1C

namespace K1C

theorem A_all (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (j : ℕ) (hj : j ≤ 2 * D.N) (hz : c (vz D κ (j + 1)) = c 0) : c (vy D κ j) ≠ c 0 := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact A_0 D hW c hc κ hκ hz
    · exact A_even D hW c hc κ i hi (by omega) hκ hz
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact A_1 D hW c hc κ (by omega) hκ hz
    · exact A_odd D hW c hc κ i hi (by omega) hκ (by rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]; exact hz)

theorem B_all (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2)
    (p : ℕ) (hp : p ≤ 2 * D.N + 1) (hy : c (vy D κ p) ≠ c 0) : c (vz D κ p) = c 0 := by
  by_contra hz
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' p
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact B_0 D hW c hc κ hκ hy hz
    · exact B_even D hW c hc κ i hi (by omega) hκ hy hz
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact B_1 D hW c hc κ hκ hy hz
    · exact B_odd D hW c hc κ i hi (by omega) hκ hy hz

theorem prop_down (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (hc : (dissNet D).RobustOpt c) (κ : ℕ) (hκ : κ < 2) :
    ∀ j, j ≤ 2 * D.N + 1 → c (vy D κ j) ≠ c 0 → ∀ p ≤ j, c (vy D κ p) ≠ c 0 ∧ c (vz D κ p) = c 0 := by
  intro j
  induction j with
  | zero =>
    intro hj hy p hp
    obtain rfl : p = 0 := by omega
    exact ⟨hy, B_all D hW c hc κ hκ 0 hj hy⟩
  | succ j ih =>
    intro hj hy p hp
    have hz := B_all D hW c hc κ hκ (j + 1) hj hy
    have hy' := A_all D hW c hc κ hκ j (by omega) hz
    rcases Nat.lt_or_ge p (j + 1) with h | h
    · exact ih (by omega) hy' p (by omega)
    · obtain rfl : p = j + 1 := by omega
      exact ⟨hy, hz⟩

end K1C

open K1C in
theorem solution (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    ∀ κ < 2,
      (∀ k, 1 ≤ k → k ≤ D.n → BNet.blk c (v7 D κ k 0) = !BNet.blk c (vd κ)) ∧
      (BNet.blk c (vd κ) = true → ∀ k, 1 ≤ k → k ≤ D.n →
        BNet.blk c (v7 D κ k 1) ≠ BNet.blk c (v7 D κ k 3) ∧ BNet.blk c (v7 D κ k 2) ≠ BNet.blk c (v7 D κ k 3)) ∧
      (BNet.blk c (vd κ) = false → ∀ k, 1 ≤ k → k ≤ D.n →
        BNet.blk c (vg D κ (2 * D.m + k) 0) = BNet.blk c (vg D κ (2 * D.m + D.n + k) 0) →
        BNet.blk c (vg D κ (2 * D.m + k) 0) ≠ BNet.blk c (v7 D κ k 3)) ∧
      (∀ j, 1 ≤ j → j ≤ 2 * D.N + 1 → BNet.blk c (vz D κ j) = true → BNet.blk c (vy D κ (j - 1)) = false) ∧
      (∀ j, j ≤ 2 * D.N + 1 → BNet.blk c (vy D κ j) = false →
        ∀ p ≤ j, BNet.blk c (vy D κ p) = false ∧ BNet.blk c (vz D κ p) = true) := by
  have h01 := hc.1
  have bt : ∀ v, BNet.blk c v = true ↔ c v = c 0 := by intro v; simp [BNet.blk]
  have bf : ∀ v, BNet.blk c v = false ↔ c v ≠ c 0 := by intro v; simp [BNet.blk]
  have bne : ∀ u v, BNet.blk c u ≠ BNet.blk c v ↔ c u ≠ c v := by
    intro u v; unfold BNet.blk
    cases c 0 <;> cases c u <;> cases c v <;> simp
  have beq : ∀ u v, BNet.blk c u = BNet.blk c v ↔ c u = c v := by
    intro u v; unfold BNet.blk
    cases c 0 <;> cases c u <;> cases c v <;> simp
  intro κ hκ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk hkn
    have h := claim447 D hW c hc κ k hκ hk hkn
    unfold BNet.blk
    revert h
    cases c 0 <;> cases c (v7 D κ k 0) <;> cases c (vd κ) <;> simp
  · intro hd k hk hkn
    rw [bt] at hd
    rw [bne, bne]
    exact ⟨L446_th1 D hW c hc κ k hκ hk hkn hd, L446_th2 D hW c hc κ k hκ hk hkn hd⟩
  · intro hd k hk hkn hw
    rw [bf] at hd
    rw [beq] at hw
    rw [bne]
    exact L446_eta D hW c hc κ k hκ hk hkn hd hw
  · intro j hj1 hj hz
    rw [bt] at hz
    rw [bf]
    exact A_all D hW c hc κ hκ (j - 1) (by omega) (by rw [show j - 1 + 1 = j by omega]; exact hz)
  · intro j hj hy p hp
    rw [bf] at hy
    obtain ⟨h1, h2⟩ := prop_down D hW c hc κ hκ j hj hy p hp
    exact ⟨(bf _).2 h1, (bt _).2 h2⟩

