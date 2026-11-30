-- Prove2me | solution 1 for ContiguousCake597.Approximate.HD.pcNet_sound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:12:25.447735+00:00
-- url     : https://prove2.me/submissions/df58608d-f736-4668-9856-406d0a8abea1

import Definitions.hex_96.hex_b6.Def_ContiguousCake597_Approximate_HDPC

namespace ContiguousCake597.Approximate.HD

theorem hc2_lt_mul_add {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, one_mul] at this; omega

theorem hc2_divmod {d p q : ℕ} (hq : q < d) : (p * d + q) / d = p ∧ (p * d + q) % d = q := by
  have hd : 0 < d := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hq, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem pcNet_length (C : ConstrSOSP.Circuit) (N M : ℕ) : (pcNet C N M).length = pcLen C N M := by
  simp [pcNet]

theorem pcNet_getElem (C : ConstrSOSP.Circuit) (N M k : ℕ) (hk : k < (pcNet C N M).length) :
    (pcNet C N M)[k] = pcGate C N M k := by
  simp [pcNet]

theorem pcNet_getElem? (C : ConstrSOSP.Circuit) (N M k : ℕ) (hk : k < pcLen C N M) :
    (pcNet C N M)[k]? = some (pcGate C N M k) := by
  simp [pcNet, hk]

theorem pcC0_eq (N M : ℕ) : pcC0 N M = N * M + N * M * (2 * pcK N M) := rfl

theorem pcLeaf_lt (N M k i j : ℕ) (hk : k < pcK N M) (hi : i < N) (hj : j < M) :
    pcLeaf N M k i j < pcC0 N M := by
  unfold pcLeaf pcC0
  have h1 : i * M + j < N * M := hc2_lt_mul_add hi hj
  have h2 : (i * M + j) * (2 * pcK N M) + 2 * k < N * M * (2 * pcK N M) :=
    hc2_lt_mul_add h1 (by omega)
  omega

theorem pcLeaf_ge (N M k i j : ℕ) : N * M ≤ pcLeaf N M k i j := by
  unfold pcLeaf; omega

theorem pcO0_ge (C : ConstrSOSP.Circuit) (N M : ℕ) : pcC0 N M ≤ pcO0 C N M := by
  unfold pcO0; omega

theorem pcO0_lt (C : ConstrSOSP.Circuit) (N M : ℕ) : pcO0 C N M + 1 < pcLen C N M := by
  unfold pcLen pcT0; omega

theorem pcWire_lt (C : ConstrSOSP.Circuit) (N M c w : ℕ) (hM : 1 ≤ M) (hc : c < pcK N M)
    (hw : w < N * M + C.gates.length) : pcWire C N M c w < pcO0 C N M := by
  unfold pcWire
  split_ifs with h
  · have := pcLeaf_lt N M c (w / M) (w % M) hc ((Nat.div_lt_iff_lt_mul (by omega)).2 h)
      (Nat.mod_lt _ (by omega))
    have := pcO0_ge C N M; omega
  · unfold pcO0
    have : c * C.gates.length + (w - N * M) < pcK N M * C.gates.length :=
      hc2_lt_mul_add hc (by omega)
    omega

theorem pcA_lt (C : ConstrSOSP.Circuit) (N M i s t : ℕ) (hi : i < N) (hs : s ≤ pcK N M)
    (ht : t ≤ pcK N M) : pcA C N M i s t < pcLen C N M := by
  have := pcO0_lt C N M
  unfold pcA
  split_ifs with h1 h2
  · omega
  · omega
  · unfold pcLen
    have a1 : i * pcK N M + (s - 1) < N * pcK N M := hc2_lt_mul_add hi (by omega)
    have a2 : (i * pcK N M + (s - 1)) * pcK N M + (t - 1) < N * pcK N M * pcK N M :=
      hc2_lt_mul_add a1 (by omega)
    omega

theorem pcV_lt (C : ConstrSOSP.Circuit) (hC : C.WF) (N M i c : ℕ) (hM : 1 ≤ M)
    (hn : C.n = N * M) (hi : i < N) (hc : c < pcK N M) : pcV C N M i c < pcO0 C N M := by
  unfold pcV
  apply pcWire_lt C N M c _ hM hc
  have hlen : i < C.outs.length := by
    rw [hC.2.1, hn]; exact lt_of_lt_of_le hi (Nat.le_mul_of_pos_right N hM)
  rw [List.getD_eq_getElem _ _ hlen, ← hn]
  exact hC.2.2 _ (List.getElem_mem hlen)

theorem pcGate_u (C : ConstrSOSP.Circuit) (N M i j : ℕ) (hi : i < N) (hj : j < M) :
    pcGate C N M (i * M + j) = .copy (pcA C N M i (pcK N M) (pcSel N M j)) := by
  have h1 : i * M + j < N * M := hc2_lt_mul_add hi hj
  obtain ⟨d1, d2⟩ := hc2_divmod (p := i) hj
  simp only [pcGate, if_pos h1, d1, d2]

def pcRoot (N M p t : ℕ) : ℕ := if t = 0 then p else N * M + p * (2 * pcK N M) + 2 * (t - 1) + 1

theorem pcGate_purA (C : ConstrSOSP.Circuit) (N M p t : ℕ) (hp : p < N * M) (ht : t < pcK N M) :
    pcGate C N M (N * M + p * (2 * pcK N M) + 2 * t) = .purA (pcRoot N M p t) := by
  have h1 : p * (2 * pcK N M) + 2 * t < N * M * (2 * pcK N M) := hc2_lt_mul_add hp (by omega)
  have h2 : ¬ (N * M + p * (2 * pcK N M) + 2 * t < N * M) := by omega
  have h3 : N * M + p * (2 * pcK N M) + 2 * t < pcC0 N M := by rw [pcC0_eq]; omega
  obtain ⟨d1, d2⟩ := hc2_divmod (p := p) (show 2 * t < 2 * pcK N M by omega)
  have e : N * M + p * (2 * pcK N M) + 2 * t - N * M = p * (2 * pcK N M) + 2 * t := by omega
  simp only [pcGate, if_neg h2, if_pos h3, e, pcPurGate, d1, d2, pcRoot]
  have : 2 * t / 2 = t := by omega
  simp [this]

theorem pcGate_purB (C : ConstrSOSP.Circuit) (N M p t : ℕ) (hp : p < N * M) (ht : t < pcK N M) :
    pcGate C N M (N * M + p * (2 * pcK N M) + 2 * t + 1) = .purB (pcRoot N M p t) := by
  have h1 : p * (2 * pcK N M) + (2 * t + 1) < N * M * (2 * pcK N M) := hc2_lt_mul_add hp (by omega)
  have h2 : ¬ (N * M + p * (2 * pcK N M) + 2 * t + 1 < N * M) := by omega
  have h3 : N * M + p * (2 * pcK N M) + 2 * t + 1 < pcC0 N M := by rw [pcC0_eq]; omega
  obtain ⟨d1, d2⟩ := hc2_divmod (p := p) (show 2 * t + 1 < 2 * pcK N M by omega)
  have e : N * M + p * (2 * pcK N M) + 2 * t + 1 - N * M = p * (2 * pcK N M) + (2 * t + 1) := by
    omega
  simp only [pcGate, if_neg h2, if_pos h3, e, pcPurGate, d1, d2, pcRoot]
  have : (2 * t + 1) / 2 = t := by omega
  have h' : (2 * t + 1) % 2 = 1 := by omega
  simp [this, h']

theorem pcGate_circ (C : ConstrSOSP.Circuit) (N M c g : ℕ) (hc : c < pcK N M)
    (hg : g < C.gates.length) :
    pcGate C N M (pcC0 N M + c * C.gates.length + g) = pcTrGate C N M c C.gates[g] := by
  have h1 : c * C.gates.length + g < pcK N M * C.gates.length := hc2_lt_mul_add hc hg
  have h2 : ¬ (pcC0 N M + c * C.gates.length + g < N * M) := by rw [pcC0_eq]; omega
  have h3 : ¬ (pcC0 N M + c * C.gates.length + g < pcC0 N M) := by omega
  have h4 : pcC0 N M + c * C.gates.length + g < pcO0 C N M := by unfold pcO0; omega
  obtain ⟨d1, d2⟩ := hc2_divmod (p := c) hg
  have e : pcC0 N M + c * C.gates.length + g - pcC0 N M = c * C.gates.length + g := by omega
  simp only [pcGate, if_neg h2, if_neg h3, if_pos h4, e, d1, d2, List.getD_eq_getElem _ _ hg]

theorem pcGate_one (C : ConstrSOSP.Circuit) (N M : ℕ) : pcGate C N M (pcO0 C N M) = .one := by
  have h2 : ¬ (pcO0 C N M < N * M) := by have := pcO0_ge C N M; rw [pcC0_eq] at this; omega
  have h3 : ¬ (pcO0 C N M < pcC0 N M) := by have := pcO0_ge C N M; omega
  simp only [pcGate, if_neg h2, if_neg h3, lt_irrefl, if_false, if_true]

theorem pcGate_zero (C : ConstrSOSP.Circuit) (N M : ℕ) :
    pcGate C N M (pcO0 C N M + 1) = .not (pcO0 C N M) := by
  have h2 : ¬ (pcO0 C N M + 1 < N * M) := by have := pcO0_ge C N M; rw [pcC0_eq] at this; omega
  have h3 : ¬ (pcO0 C N M + 1 < pcC0 N M) := by have := pcO0_ge C N M; omega
  have h4 : ¬ (pcO0 C N M + 1 < pcO0 C N M) := by omega
  have h5 : ¬ (pcO0 C N M + 1 = pcO0 C N M) := by omega
  simp only [pcGate, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true]

theorem pcGate_th_of (C : ConstrSOSP.Circuit) (N M r : ℕ) :
    pcGate C N M (pcT0 C N M + r) = pcThGate C N M r := by
  have hT : pcT0 C N M = pcO0 C N M + 2 := rfl
  have h2 : ¬ (pcT0 C N M + r < N * M) := by have := pcO0_ge C N M; rw [pcC0_eq] at this; omega
  have h3 : ¬ (pcT0 C N M + r < pcC0 N M) := by have := pcO0_ge C N M; omega
  have h4 : ¬ (pcT0 C N M + r < pcO0 C N M) := by omega
  have h5 : ¬ (pcT0 C N M + r = pcO0 C N M) := by omega
  have h6 : ¬ (pcT0 C N M + r = pcO0 C N M + 1) := by omega
  have e : pcT0 C N M + r - pcT0 C N M = r := by omega
  simp only [pcGate, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, e]

theorem pcThGate_dec (C : ConstrSOSP.Circuit) (N M i s t e : ℕ) (hs : s < pcK N M)
    (ht : t < pcK N M) (he : e < 2) :
    pcThGate C N M (((i * pcK N M + s) * pcK N M + t) * 2 + e) =
      if e = 0 then .and (pcA C N M i s t) (pcV C N M i s)
      else .or (pcA C N M i s (t + 1)) (pcT0 C N M + ((i * pcK N M + s) * pcK N M + t) * 2) := by
  obtain ⟨a1, a2⟩ := hc2_divmod (p := (i * pcK N M + s) * pcK N M + t) he
  obtain ⟨b1, b2⟩ := hc2_divmod (p := i * pcK N M + s) ht
  obtain ⟨c1, c2⟩ := hc2_divmod (p := i) hs
  simp only [pcThGate, a1, a2, b1, b2, c1, c2, Nat.add_sub_cancel]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · simp
  · simp

theorem pcGate_and (C : ConstrSOSP.Circuit) (N M i s t : ℕ) (hs : s < pcK N M) (ht : t < pcK N M) :
    pcGate C N M (pcT0 C N M + ((i * pcK N M + s) * pcK N M + t) * 2) =
      .and (pcA C N M i s t) (pcV C N M i s) := by
  have := pcThGate_dec C N M i s t 0 hs ht (by omega)
  simp only [add_zero, if_true] at this
  rw [pcGate_th_of, this]

theorem pcGate_or (C : ConstrSOSP.Circuit) (N M i s t : ℕ) (hs : s < pcK N M) (ht : t < pcK N M) :
    pcGate C N M (pcT0 C N M + ((i * pcK N M + s) * pcK N M + t) * 2 + 1) =
      .or (pcA C N M i s (t + 1)) (pcT0 C N M + ((i * pcK N M + s) * pcK N M + t) * 2) := by
  have := pcThGate_dec C N M i s t 1 hs ht (by omega)
  simp only [one_ne_zero, if_false] at this
  rw [Nat.add_assoc, pcGate_th_of, this]

theorem pcA_succ (C : ConstrSOSP.Circuit) (N M i s t : ℕ) :
    pcA C N M i (s + 1) (t + 1) = pcT0 C N M + ((i * pcK N M + s) * pcK N M + t) * 2 + 1 := by
  simp [pcA]

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

theorem pcK_pos (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) : 1 ≤ pcK N M := by
  unfold pcK
  have : 1 ≤ N * M := Nat.mul_pos hN hM
  have : 1 ≤ N * M * M := Nat.mul_pos this hM
  have : 3 * N * M * M = 3 * (N * M * M) := by ring
  omega

theorem pcSel_le (N M j : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) : pcSel N M j ≤ pcK N M := by
  unfold pcSel
  have : 1 ≤ N * M * (j + 1) := Nat.mul_pos (Nat.mul_pos hN hM) (by omega)
  have : 2 * N * M * (j + 1) = 2 * (N * M * (j + 1)) := by ring
  omega

theorem hc2_pur_decomp (N M k : ℕ) (hK : 1 ≤ pcK N M) (h1 : N * M ≤ k) (h2 : k < pcC0 N M) :
    ∃ p t e, p < N * M ∧ t < pcK N M ∧ e < 2 ∧ k = N * M + p * (2 * pcK N M) + 2 * t + e := by
  have hr : k - N * M < N * M * (2 * pcK N M) := by rw [pcC0_eq] at h2; omega
  refine ⟨(k - N * M) / (2 * pcK N M), (k - N * M) % (2 * pcK N M) / 2,
    (k - N * M) % (2 * pcK N M) % 2, (Nat.div_lt_iff_lt_mul (by omega)).2 hr, ?_, Nat.mod_lt _ (by omega), ?_⟩
  · have := Nat.mod_lt (k - N * M) (show 0 < 2 * pcK N M by omega); omega
  · have := Nat.div_add_mod' (k - N * M) (2 * pcK N M)
    have := Nat.div_add_mod ((k - N * M) % (2 * pcK N M)) 2
    omega

theorem hc2_circ_decomp (C : ConstrSOSP.Circuit) (N M k : ℕ) (h1 : pcC0 N M ≤ k)
    (h2 : k < pcO0 C N M) :
    ∃ c g, c < pcK N M ∧ g < C.gates.length ∧ k = pcC0 N M + c * C.gates.length + g := by
  have hr : k - pcC0 N M < pcK N M * C.gates.length := by unfold pcO0 at h2; omega
  have hG : 0 < C.gates.length := by
    rcases Nat.eq_zero_or_pos C.gates.length with h | h
    · rw [h, Nat.mul_zero] at hr; omega
    · exact h
  refine ⟨(k - pcC0 N M) / C.gates.length, (k - pcC0 N M) % C.gates.length,
    (Nat.div_lt_iff_lt_mul hG).2 hr, Nat.mod_lt _ hG, ?_⟩
  have := Nat.div_add_mod' (k - pcC0 N M) C.gates.length
  omega

theorem hc2_th_decomp (C : ConstrSOSP.Circuit) (N M k : ℕ) (hK : 1 ≤ pcK N M)
    (h1 : pcT0 C N M ≤ k) (h2 : k < pcLen C N M) :
    ∃ i s t e, i < N ∧ s < pcK N M ∧ t < pcK N M ∧ e < 2 ∧
      k = pcT0 C N M + ((i * pcK N M + s) * pcK N M + t) * 2 + e := by
  have hr : k - pcT0 C N M < N * pcK N M * pcK N M * 2 := by unfold pcLen at h2; omega
  set K := pcK N M
  set r := k - pcT0 C N M
  have hb : r / 2 < N * K * K := (Nat.div_lt_iff_lt_mul (by omega)).2 hr
  have hb2 : r / 2 / K < N * K := (Nat.div_lt_iff_lt_mul (by omega)).2 hb
  have hb3 : r / 2 / K / K < N := (Nat.div_lt_iff_lt_mul (by omega)).2 hb2
  refine ⟨r / 2 / K / K, r / 2 / K % K, r / 2 % K, r % 2, hb3, Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  have e1 := Nat.div_add_mod' r 2
  have e2 := Nat.div_add_mod' (r / 2) K
  have e3 := Nat.div_add_mod' (r / 2 / K) K
  rw [← e3] at e2
  omega

theorem pcNet_wf (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M)
    (hn : C.n = N * M) (hN' : N ≤ C.n) : KNetWF (pcNet C N M) ∧ pcNet C N M ≠ [] := by
  have hM1 : 1 ≤ M := by omega
  have hK := pcK_pos N M hN hM1
  have hNM : 1 ≤ N * M := Nat.mul_pos hN hM1
  have hL := pcO0_lt C N M
  have hC0 := pcO0_ge C N M
  have hT : pcT0 C N M = pcO0 C N M + 2 := rfl
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk' : k < pcLen C N M := by rwa [pcNet_length] at hk
    rw [pcNet_getElem]
    simp only [pcNet_length]
    by_cases r0 : k < N * M
    · -- original inputs
      have e := Nat.div_add_mod' k M
      have hi : k / M < N := (Nat.div_lt_iff_lt_mul (by omega)).2 r0
      have hj : k % M < M := Nat.mod_lt _ (by omega)
      rw [← e, pcGate_u C N M _ _ hi hj]
      exact pcA_lt C N M _ _ _ hi le_rfl (pcSel_le N M _ hN hM1)
    by_cases r1 : k < pcC0 N M
    · obtain ⟨p, t, e, hp, ht, he, rfl⟩ := hc2_pur_decomp N M k hK (by omega) r1
      have hroot : pcRoot N M p t < N * M + p * (2 * pcK N M) + 2 * t := by
        unfold pcRoot; split_ifs <;> omega
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · rw [add_zero, pcGate_purA C N M p t hp ht]
        refine ⟨lt_trans hroot (by simpa using hk'), ?_⟩
        have h1 := hc2_lt_mul_add hp (show 2 * t + 1 < 2 * pcK N M by omega)
        have h2 : N * M + p * (2 * pcK N M) + 2 * t + 1 < pcC0 N M := by rw [pcC0_eq]; omega
        rw [pcNet_getElem? C N M _ (by omega), pcGate_purB C N M p t hp ht]
      · rw [pcGate_purB C N M p t hp ht]
        refine ⟨lt_trans (lt_trans hroot (Nat.lt_succ_self _)) hk', by omega, ?_⟩
        rw [Nat.add_sub_cancel, pcNet_getElem? C N M _ (by omega), pcGate_purA C N M p t hp ht]
    by_cases r2 : k < pcO0 C N M
    · obtain ⟨c, g, hc, hg, rfl⟩ := hc2_circ_decomp C N M k (by omega) r2
      rw [pcGate_circ C N M c g hc hg]
      have hwf := hC.1 g hg
      have hw : ∀ a, a < C.n + g → pcWire C N M c a < pcLen C N M := fun a ha =>
        lt_trans (pcWire_lt C N M c a hM1 hc (by omega)) (by omega)
      revert hwf
      cases C.gates[g] with
      | andG a b => intro hwf; exact ⟨hw a hwf.1, hw b hwf.2⟩
      | orG a b => intro hwf; exact ⟨hw a hwf.1, hw b hwf.2⟩
      | notG a => intro hwf; exact hw a hwf
    by_cases r3 : k = pcO0 C N M
    · subst r3; rw [pcGate_one]; trivial
    by_cases r4 : k = pcO0 C N M + 1
    · subst r4; rw [pcGate_zero]; show pcO0 C N M < pcLen C N M; omega
    · obtain ⟨i, s, t, e, hi, hs, ht, he, rfl⟩ := hc2_th_decomp C N M k hK (by omega) hk'
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
      · rw [add_zero, pcGate_and C N M i s t hs ht]
        exact ⟨pcA_lt C N M i s t hi hs.le ht.le,
          lt_trans (pcV_lt C hC N M i s hM1 hn hi hs) (by omega)⟩
      · rw [pcGate_or C N M i s t hs ht]
        exact ⟨pcA_lt C N M i s (t + 1) hi hs.le ht, by omega⟩
  · intro h
    have := congrArg List.length h
    rw [pcNet_length] at this
    simp at this; omega

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

open Classical

theorem hc2_sat (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) (k : ℕ) (hk : k < pcLen C N M) : KG.Sat x k (pcGate C N M k) := by
  have := hx k (by rw [pcNet_length]; exact hk)
  rwa [pcNet_getElem] at this

theorem hc2_chain_root (x : ℕ → Option Bool) (L R : ℕ → ℕ) (K : ℕ)
    (h : ∀ t < K, (∀ b, x (R t) = some b → x (L t) = some b ∧ x (R (t+1)) = some b) ∧
      ((x (L t)).isSome ∨ (x (R (t+1))).isSome))
    (b : Bool) (t0 t : ℕ) (h1 : t0 ≤ t) (h2 : t ≤ K) (h3 : x (R t0) = some b) : x (R t) = some b := by
  induction t, h1 using Nat.le_induction with
  | base => exact h3
  | succ n hn ih => exact ((h n (by omega)).1 b (ih (by omega))).2

theorem hc2_chain_leaf (x : ℕ → Option Bool) (L R : ℕ → ℕ) (K : ℕ)
    (h : ∀ t < K, (∀ b, x (R t) = some b → x (L t) = some b ∧ x (R (t+1)) = some b) ∧
      ((x (L t)).isSome ∨ (x (R (t+1))).isSome))
    (b : Bool) (t0 t : ℕ) (h1 : t0 ≤ t) (h2 : t < K) (h3 : x (R t0) = some b) : x (L t) = some b :=
  ((h t h2).1 b (hc2_chain_root x L R K h b t0 t h1 h2.le h3)).1

theorem hc2_chain_uniq (x : ℕ → Option Bool) (L R : ℕ → ℕ) (K : ℕ)
    (h : ∀ t < K, (∀ b, x (R t) = some b → x (L t) = some b ∧ x (R (t+1)) = some b) ∧
      ((x (L t)).isSome ∨ (x (R (t+1))).isSome))
    (s s' : ℕ) (h1 : s < s') (h2 : s' < K) (h3 : x (L s) = none) : x (L s') ≠ none := by
  rcases (h s (by omega)).2 with h4 | h4
  · rw [h3] at h4; simp at h4
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h4
    rw [hc2_chain_leaf x L R K h b (s+1) s' h1 h2 hb]; simp

theorem hc2_pur_hyp (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) (p : ℕ) (hp : p < N * M) :
    ∀ t < pcK N M, (∀ b, x (pcRoot N M p t) = some b →
        x (N * M + p * (2 * pcK N M) + 2 * t) = some b ∧ x (pcRoot N M p (t+1)) = some b) ∧
      ((x (N * M + p * (2 * pcK N M) + 2 * t)).isSome ∨ (x (pcRoot N M p (t+1))).isSome) := by
  intro t ht
  have hlt : N * M + p * (2 * pcK N M) + 2 * t < pcLen C N M := by
    have h1 := hc2_lt_mul_add hp (show 2 * t < 2 * pcK N M by omega)
    have := pcO0_ge C N M; have := pcO0_lt C N M; rw [pcC0_eq] at *; omega
  have hs := hc2_sat C N M x hx _ hlt
  rw [pcGate_purA C N M p t hp ht] at hs
  have e : pcRoot N M p (t+1) = N * M + p * (2 * pcK N M) + 2 * t + 1 := by simp [pcRoot]
  rw [e]; exact hs

theorem hc2_leaf_of_root (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) (i j : ℕ) (hi : i < N) (hj : j < M) (b : Bool)
    (hb : x (i * M + j) = some b) (k : ℕ) (hk : k < pcK N M) : x (pcLeaf N M k i j) = some b := by
  have hp : i * M + j < N * M := hc2_lt_mul_add hi hj
  exact hc2_chain_leaf x (fun t => N * M + (i * M + j) * (2 * pcK N M) + 2 * t)
    (pcRoot N M (i * M + j)) _ (hc2_pur_hyp C N M x hx _ hp) b 0 k (Nat.zero_le _) hk
    (by simpa [pcRoot] using hb)

def pcGood (N M : ℕ) (x : ℕ → Option Bool) (k : ℕ) : Prop :=
  ∀ i < N, ∀ j < M, x (pcLeaf N M k i j) ≠ none

theorem hc2_bad_card (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) :
    ((Finset.range (pcK N M)).filter (fun k => ¬ pcGood N M x k)).card ≤ N * M := by
  have hsub : (Finset.range (pcK N M)).filter (fun k => ¬ pcGood N M x k) ⊆
      (Finset.range (N * M)).biUnion (fun p => (Finset.range (pcK N M)).filter
        (fun k => x (N * M + p * (2 * pcK N M) + 2 * k) = none)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk, hk2⟩ := hk
    simp only [pcGood, not_forall, not_not] at hk2
    obtain ⟨i, hi, j, hj, h⟩ := hk2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨i * M + j, hc2_lt_mul_add hi hj, hk, h⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  have : ∀ p ∈ Finset.range (N * M), ((Finset.range (pcK N M)).filter
      (fun k => x (N * M + p * (2 * pcK N M) + 2 * k) = none)).card ≤ 1 := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have hh := hc2_pur_hyp C N M x hx p hp
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hb.2 (hc2_chain_uniq x _ _ _ hh a b h hb.1 ha.2)
    · exact h
    · exact absurd ha.2 (hc2_chain_uniq x _ _ _ hh b a h ha.1 hb.2)
  calc _ ≤ ∑ _p ∈ Finset.range (N * M), 1 := Finset.sum_le_sum this
    _ = N * M := by simp

def hc2Step (ws : List Bool) (g : ConstrSOSP.Gate) : List Bool :=
  ws ++ [match g with
      | ConstrSOSP.Gate.andG i j => ws.getD i false && ws.getD j false
      | ConstrSOSP.Gate.orG i j => ws.getD i false || ws.getD j false
      | ConstrSOSP.Gate.notG i => !(ws.getD i false)]

theorem hc2_eval_eq (C : ConstrSOSP.Circuit) (inp : List Bool) :
    C.eval inp = C.outs.map (fun o => (C.gates.foldl hc2Step inp).getD o false) := rfl

def pcBits (N M : ℕ) (x : ℕ → Option Bool) (k : ℕ) : List Bool :=
  (List.range (N * M)).map (fun w => (x (pcLeaf N M k (w / M) (w % M))).getD false)

theorem pcBits_length (N M : ℕ) (x : ℕ → Option Bool) (k : ℕ) : (pcBits N M x k).length = N * M := by
  simp [pcBits]

theorem hc2_circ (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hM : 1 ≤ M) (hn : C.n = N * M)
    (x : ℕ → Option Bool) (hx : KSat (pcNet C N M) x) (k : ℕ) (hk : k < pcK N M)
    (hg : pcGood N M x k) : ∀ m ≤ C.gates.length,
      ((C.gates.take m).foldl hc2Step (pcBits N M x k)).length = C.n + m ∧
      ∀ w < C.n + m, x (pcWire C N M k w) =
        some (((C.gates.take m).foldl hc2Step (pcBits N M x k)).getD w false) := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨by simp [pcBits_length, hn], fun w hw => ?_⟩
    simp only [List.take_zero, List.foldl_nil, Nat.add_zero] at hw ⊢
    rw [hn] at hw
    have hi : w / M < N := (Nat.div_lt_iff_lt_mul (by omega)).2 hw
    have hj : w % M < M := Nat.mod_lt _ (by omega)
    have h1 := hg _ hi _ hj
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h1
    simp only [pcWire, if_pos hw, hb, pcBits]
    rw [List.getD_eq_getElem _ _ (by simpa using hw)]
    simp [hb]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hm' : m < C.gates.length := by omega
    have et : (C.gates.take (m+1)).foldl hc2Step (pcBits N M x k) =
        hc2Step ((C.gates.take m).foldl hc2Step (pcBits N M x k)) C.gates[m] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    rw [et]
    set W := (C.gates.take m).foldl hc2Step (pcBits N M x k)
    refine ⟨by simp [hc2Step, ih1]; omega, fun w hw => ?_⟩
    rcases (show w < C.n + m ∨ w = C.n + m by omega) with hw | rfl
    · unfold hc2Step; rw [List.getD_append _ _ _ _ (by omega)]; exact ih2 w hw
    · unfold hc2Step; rw [List.getD_append_right _ _ _ _ (by omega), ih1, Nat.sub_self]
      have hwire : pcWire C N M k (C.n + m) = pcC0 N M + k * C.gates.length + m := by
        simp only [pcWire, hn, show ¬ (N * M + m < N * M) by omega, if_false]; omega
      have hlt : pcC0 N M + k * C.gates.length + m < pcLen C N M := by
        have := hc2_lt_mul_add hk hm'; have := pcO0_lt C N M; unfold pcO0 at *; omega
      have hs := hc2_sat C N M x hx _ hlt
      rw [pcGate_circ C N M k m hk hm'] at hs
      rw [hwire]
      have hwf := hC.1 m hm'
      revert hs hwf
      cases C.gates[m] with
      | andG a b =>
        intro hs hwf
        simp only [pcTrGate, KG.Sat] at hs
        have ha := ih2 a hwf.1; have hb := ih2 b hwf.2
        revert ha hb hs
        generalize W.getD a false = va; generalize W.getD b false = vb
        intro ha hb hs
        cases va <;> cases vb <;> simp_all
      | orG a b =>
        intro hs hwf
        simp only [pcTrGate, KG.Sat] at hs
        have ha := ih2 a hwf.1; have hb := ih2 b hwf.2
        revert ha hb hs
        generalize W.getD a false = va; generalize W.getD b false = vb
        intro ha hb hs
        cases va <;> cases vb <;> simp_all
      | notG a =>
        intro hs hwf
        simp only [pcTrGate, KG.Sat] at hs
        have ha := ih2 a hwf
        simp only [List.getD_cons_zero]
        exact hs _ ha

theorem hc2_out (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hM : 1 ≤ M) (hn : C.n = N * M)
    (x : ℕ → Option Bool) (hx : KSat (pcNet C N M) x) (k : ℕ) (hk : k < pcK N M)
    (hg : pcGood N M x k) (i : ℕ) (hi : i < N) :
    x (pcV C N M i k) = some ((C.eval (pcBits N M x k)).getD i false) := by
  have hlen : i < C.outs.length := by
    rw [hC.2.1, hn]; exact lt_of_lt_of_le hi (Nat.le_mul_of_pos_right N hM)
  obtain ⟨_, h2⟩ := hc2_circ C hC N M hM hn x hx k hk hg C.gates.length le_rfl
  rw [List.take_length] at h2
  rw [pcV, List.getD_eq_getElem _ _ hlen, h2 _ (hC.2.2 _ (List.getElem_mem hlen)), hc2_eval_eq,
    List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_eq_getElem hlen]
  rfl

theorem hc2_unaryDec (N M : ℕ) (x : ℕ → Option Bool) (k : ℕ) :
    unaryDec N M (pcBits N M x k) = pcPoint N M x k := by
  funext i
  unfold unaryDec pcPoint
  congr 2
  have hi := i.isLt
  have hle : (i.val + 1) * M ≤ N * M := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at hle
  apply List.ext_getElem
  · simp [pcBits_length]; omega
  · intro j h1 h2
    have hj : j < M := by simpa using h2
    simp only [List.getElem_take, List.getElem_drop, pcBits, List.getElem_map, List.getElem_range]
    obtain ⟨d1, d2⟩ := hc2_divmod (p := i.val) hj
    rw [d1, d2]

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

open Classical

noncomputable def hc2Cnt (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool) (i : ℕ) (b : Bool)
    (s : ℕ) : ℕ :=
  ((Finset.range s).filter (fun s' => x (pcV C N M i s') = some b)).card

theorem hc2Cnt_zero (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool) (i : ℕ) (b : Bool) :
    hc2Cnt C N M x i b 0 = 0 := by simp [hc2Cnt]

theorem hc2Cnt_succ (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool) (i : ℕ) (b : Bool)
    (s : ℕ) : hc2Cnt C N M x i b (s + 1) =
      hc2Cnt C N M x i b s + if x (pcV C N M i s) = some b then 1 else 0 := by
  unfold hc2Cnt; rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

theorem hc2Cnt_le (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool) (i : ℕ) (b : Bool)
    (s : ℕ) : hc2Cnt C N M x i b s ≤ s := by
  unfold hc2Cnt
  exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem hc2_one (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) : x (pcO0 C N M) = some true := by
  have := hc2_sat C N M x hx (pcO0 C N M) (by have := pcO0_lt C N M; omega)
  rwa [pcGate_one] at this

theorem hc2_zero (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) : x (pcO0 C N M + 1) = some false := by
  have := hc2_sat C N M x hx _ (pcO0_lt C N M)
  rw [pcGate_zero] at this
  exact this true (hc2_one C N M x hx)

theorem hc2_dp (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) (i : ℕ) (hi : i < N) :
    ∀ s ≤ pcK N M, ∀ t ≤ pcK N M,
      (t ≤ hc2Cnt C N M x i true s → x (pcA C N M i s t) = some true) ∧
      (s < t + hc2Cnt C N M x i false s → x (pcA C N M i s t) = some false) := by
  have hone := hc2_one C N M x hx
  have hzero := hc2_zero C N M x hx
  intro s
  induction s with
  | zero =>
    intro _ t _
    rcases t with _ | t
    · simp only [pcA, if_true]
      exact ⟨fun _ => hone, fun h => by rw [hc2Cnt_zero] at h; omega⟩
    · simp only [pcA, Nat.add_one_ne_zero, if_false, if_true]
      exact ⟨fun h => by rw [hc2Cnt_zero] at h; omega, fun _ => hzero⟩
  | succ s ih =>
    intro hs t ht
    rcases t with _ | t
    · simp only [pcA, if_true]
      exact ⟨fun _ => hone, fun h => by have := hc2Cnt_le C N M x i false (s + 1); omega⟩
    have hlt := pcA_lt C N M i (s + 1) (t + 1) hi hs ht
    rw [pcA_succ] at hlt ⊢
    have hor := hc2_sat C N M x hx _ hlt
    have hand := hc2_sat C N M x hx _ (show pcT0 C N M + ((i * pcK N M + s) * pcK N M + t) * 2 <
      pcLen C N M by omega)
    rw [pcGate_or C N M i s t (by omega) (by omega)] at hor
    rw [pcGate_and C N M i s t (by omega) (by omega)] at hand
    simp only [KG.Sat] at hor hand
    obtain ⟨i1, i2⟩ := ih (by omega) t (by omega)
    obtain ⟨j1, j2⟩ := ih (by omega) (t + 1) ht
    have c1 := hc2Cnt_succ C N M x i true s
    have c0 := hc2Cnt_succ C N M x i false s
    constructor
    · intro h
      by_cases hv : x (pcV C N M i s) = some true
      · rw [if_pos hv] at c1
        exact hor.2 (Or.inr (hand.1 (i1 (by omega)) hv))
      · rw [if_neg hv] at c1
        exact hor.2 (Or.inl (j1 (by omega)))
    · intro h
      by_cases hv : x (pcV C N M i s) = some false
      · rw [if_pos hv] at c0
        exact hor.1 (j2 (by omega)) (hand.2 (Or.inr hv))
      · rw [if_neg hv] at c0
        exact hor.1 (j2 (by omega)) (hand.2 (Or.inl (i2 (by omega))))

theorem hc2_good_card (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) :
    pcK N M ≤ ((Finset.range (pcK N M)).filter (fun k => pcGood N M x k)).card + N * M := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range (pcK N M))
    (fun k => pcGood N M x k)
  have h2 := hc2_bad_card C N M x hx
  simp only [Finset.card_range] at h1
  omega

theorem hc2_cnt_sum (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hM : 1 ≤ M)
    (hn : C.n = N * M) (x : ℕ → Option Bool) (hx : KSat (pcNet C N M) x) (i : ℕ) (hi : i < N) :
    pcK N M ≤ hc2Cnt C N M x i true (pcK N M) + hc2Cnt C N M x i false (pcK N M) + N * M := by
  have hg := hc2_good_card C N M x hx
  have hsub : (Finset.range (pcK N M)).filter (fun k => pcGood N M x k) ⊆
      (Finset.range (pcK N M)).filter (fun s' => x (pcV C N M i s') = some true) ∪
      (Finset.range (pcK N M)).filter (fun s' => x (pcV C N M i s') = some false) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    rw [hc2_out C hC N M hM hn x hx k hk.1 hk.2 i hi]
    cases (C.eval (pcBits N M x k)).getD i false <;> simp [hk.1]
  have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  unfold hc2Cnt; omega

theorem hc2_cnt_all (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) (i : ℕ) (c : Bool)
    (h : ∀ k < pcK N M, pcGood N M x k → x (pcV C N M i k) = some c) :
    pcK N M ≤ hc2Cnt C N M x i c (pcK N M) + N * M := by
  have hg := hc2_good_card C N M x hx
  have hsub : (Finset.range (pcK N M)).filter (fun k => pcGood N M x k) ⊆
      (Finset.range (pcK N M)).filter (fun s' => x (pcV C N M i s') = some c) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hk.1, h k hk.1 hk.2⟩
  have := Finset.card_le_card hsub
  unfold hc2Cnt; omega

theorem hc2_sel_arith (N M j : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M) (hj : j < M) :
    N * M * M + 1 ≤ pcSel N M j ∧ pcSel N M j + N * M ≤ pcK N M ∧
      pcK N M = 3 * (N * M * M) ∧ 1 ≤ N * M ∧ N * M ≤ N * M * M := by
  have hB : 1 ≤ N * M := Nat.mul_pos hN hM
  have hK : pcK N M = 3 * (N * M * M) := by unfold pcK; ring
  have h1 : N * M ≤ N * M * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : N * M * (j + 1) ≤ N * M * M := Nat.mul_le_mul_left _ (by omega)
  have h3 : N * M ≤ N * M * M := Nat.le_mul_of_pos_right _ hM
  have e : 2 * N * M * (j + 1) = 2 * (N * M * (j + 1)) := by ring
  unfold pcSel; rw [e, hK]; omega

theorem hc2_sel_gap (N M j j' : ℕ) (hjj : j < j') :
    pcSel N M j' + 2 * (N * M) ≤ pcSel N M j ∨ pcK N M + 1 < 2 * N * M * (j' + 1) := by
  have h2 : N * M * (j + 2) ≤ N * M * (j' + 1) := Nat.mul_le_mul_left _ (by omega)
  have e1 : 2 * N * M * (j + 1) = 2 * (N * M * (j + 1)) := by ring
  have e2 : 2 * N * M * (j' + 1) = 2 * (N * M * (j' + 1)) := by ring
  have e3 : N * M * (j + 2) = N * M * (j + 1) + N * M := by ring
  unfold pcSel; rw [e1, e2]; omega

theorem hc2_u_of_th (C : ConstrSOSP.Circuit) (N M : ℕ) (x : ℕ → Option Bool)
    (hx : KSat (pcNet C N M) x) (i j : ℕ) (hi : i < N) (hj : j < M) (b : Bool)
    (h : x (pcA C N M i (pcK N M) (pcSel N M j)) = some b) : x (i * M + j) = some b := by
  have hlt : i * M + j < pcLen C N M := by
    have := hc2_lt_mul_add hi hj; have := pcO0_ge C N M; have := pcO0_lt C N M
    rw [pcC0_eq] at *; omega
  have hs := hc2_sat C N M x hx _ hlt
  rw [pcGate_u C N M i j hi hj] at hs
  exact hs b h

theorem hc2_sel_const (C : ConstrSOSP.Circuit) (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : ℕ → Option Bool) (hx : KSat (pcNet C N M) x) (i : ℕ) (hi : i < N) (c : Bool)
    (hc : pcK N M ≤ hc2Cnt C N M x i c (pcK N M) + N * M) (j : ℕ) (hj : j < M) :
    x (i * M + j) = some c := by
  apply hc2_u_of_th C N M x hx i j hi hj
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc2_sel_arith N M j hN hM hj
  have hle := pcSel_le N M j hN hM
  obtain ⟨d1, d2⟩ := hc2_dp C N M x hx i hi (pcK N M) le_rfl (pcSel N M j) hle
  cases c
  · exact d2 (by omega)
  · exact d1 (by omega)

theorem hc2_sel_uniq (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hn : C.n = N * M) (x : ℕ → Option Bool) (hx : KSat (pcNet C N M) x) (i : ℕ) (hi : i < N)
    (j j' : ℕ) (hj : j < M) (hj' : j' < M) (h1 : x (i * M + j) = none)
    (h2 : x (i * M + j') = none) : j = j' := by
  have hsum := hc2_cnt_sum C hC N M hM hn x hx i hi
  have imp : ∀ jj < M, x (i * M + jj) = none →
      hc2Cnt C N M x i true (pcK N M) < pcSel N M jj ∧
      pcSel N M jj + hc2Cnt C N M x i false (pcK N M) ≤ pcK N M := by
    intro jj hjj hn'
    obtain ⟨d1, d2⟩ := hc2_dp C N M x hx i hi (pcK N M) le_rfl (pcSel N M jj)
      (pcSel_le N M jj hN hM)
    constructor
    · by_contra hc
      rw [hc2_u_of_th C N M x hx i jj hi hjj true (d1 (by omega))] at hn'; simp at hn'
    · by_contra hc
      rw [hc2_u_of_th C N M x hx i jj hi hjj false (d2 (by omega))] at hn'; simp at hn'
  have key : ∀ a b, a < M → b < M → a < b → x (i * M + a) = none → x (i * M + b) = none →
      False := by
    intro a b ha hb hab h1 h2
    obtain ⟨p1, p2⟩ := imp a ha h1
    obtain ⟨q1, q2⟩ := imp b hb h2
    obtain ⟨_, _, a3, _, a5⟩ := hc2_sel_arith N M b hN hM hb
    have hbM : N * M * (b + 1) ≤ N * M * M := Nat.mul_le_mul_left _ (by omega)
    have e2 : 2 * N * M * (b + 1) = 2 * (N * M * (b + 1)) := by ring
    rcases hc2_sel_gap N M a b hab with g | g
    · omega
    · rw [e2] at g; omega
  rcases lt_trichotomy j j' with h | h | h
  · exact (key j j' hj hj' h h1 h2).elim
  · exact h
  · exact (key j' j hj' hj h h2 h1).elim

end ContiguousCake597.Approximate.HD

namespace ContiguousCake597.Approximate.HD

theorem hc2_count_close (f g : ℕ → Bool) (j0 : ℕ) : ∀ M : ℕ, (∀ jj < M, jj ≠ j0 → f jj = g jj) →
    ((List.range M).map f).count true ≤
      ((List.range M).map g).count true + (if j0 < M then 1 else 0) := by
  intro M
  induction M with
  | zero => intro _; simp
  | succ M ih =>
    intro h
    have ih' := ih (fun jj hjj hne => h jj (by omega) hne)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.count_append,
      List.count_cons, List.count_nil]
    by_cases hM : M = j0
    · subst hM
      simp only [lt_irrefl, if_false] at ih'
      simp only [Nat.lt_succ_self, if_true]
      split_ifs <;> omega
    · have := h M (by omega) hM
      rw [this]
      split_ifs at ih' ⊢ <;> omega

theorem hc2_max_close (a b : ℕ) (h : a ≤ b + 1) : max 1 a ≤ max 1 b + 1 := by
  rcases le_total 1 a with h1 | h1 <;> rcases le_total 1 b with h2 | h2 <;>
    simp [h1, h2] <;> omega

open Classical in

theorem pcNet_sound (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M)
    (hn : C.n = N * M) (hN' : N ≤ C.n) (I : SSInst) (hIN : I.N = N) (hIw : ∀ i, I.w i = M)
    (hlam : ∀ bs : List Bool, bs.length = N * M → ∀ i : Fin N,
      (C.eval bs).getD i.val false = I.lab (fun j => unaryDec N M bs (Fin.cast hIN j)) (Fin.cast hIN.symm i))
    (hB : I.Boundary) (x : ℕ → Option Bool) (hx : KSat (pcNet C N M) x) :
    ∃ X : List (Fin I.N → ℕ), I.Sol X ∧
      ∀ y ∈ X, ∃ k < 3 * N * M * M, y = fun j => pcPoint N M x k (Fin.cast hIN j) := by
  have hM1 : 1 ≤ M := by omega
  let pt : ℕ → Fin I.N → ℕ := fun k j => pcPoint N M x k (Fin.cast hIN j)
  let gl := (List.range (pcK N M)).filter (fun k => decide (pcGood N M x k))
  have hgl : ∀ k, k ∈ gl ↔ k < pcK N M ∧ pcGood N M x k := by
    intro k; simp [gl]
  have hmem : ∀ y, y ∈ gl.map pt ↔ ∃ k, (k < pcK N M ∧ pcGood N M x k) ∧ pt k = y := by
    intro y; simp only [List.mem_map, hgl]

  have hlab : ∀ k < pcK N M, pcGood N M x k → ∀ j : Fin I.N,
      x (pcV C N M (Fin.cast hIN j).val k) = some (I.lab (pt k) j) := by
    intro k hk hg j
    rw [hc2_out C hC N M hM1 hn x hx k hk hg _ (Fin.cast hIN j).isLt]
    have := hlam (pcBits N M x k) (pcBits_length N M x k) (Fin.cast hIN j)
    rw [this, hc2_unaryDec]
    rfl

  have hbox : ∀ k, I.InBox (pt k) := by
    intro k j
    have hc : ((List.range M).map (fun jj => (x (pcLeaf N M k (Fin.cast hIN j) jj)).getD false)).count
        true ≤ M := by
      have := List.count_le_length (a := true)
        (l := (List.range M).map (fun jj => (x (pcLeaf N M k (Fin.cast hIN j) jj)).getD false))
      simpa using this
    refine ⟨le_max_left _ _, ?_⟩
    rw [hIw]
    exact max_le hM1 hc
  refine ⟨gl.map pt, ⟨fun y hy => ?_, fun y hy y' hy' j => ?_, fun j b => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨k, _, rfl⟩ := (hmem y).1 hy
    exact hbox k
  · obtain ⟨k, ⟨hk, hg⟩, rfl⟩ := (hmem y).1 hy
    obtain ⟨k', ⟨hk', hg'⟩, rfl⟩ := (hmem y').1 hy'
    set i := (Fin.cast hIN j).val with hi_def
    have hi : i < N := (Fin.cast hIN j).isLt

    obtain ⟨j0, hj0⟩ : ∃ j0, ∀ jj < M, jj ≠ j0 → x (i * M + jj) ≠ none := by
      by_cases hex : ∃ jj < M, x (i * M + jj) = none
      · obtain ⟨j0, hj0M, hj0⟩ := hex
        refine ⟨j0, fun jj hjj hne hnone => hne ?_⟩
        exact hc2_sel_uniq C hC N M hN hM1 hn x hx i hi jj j0 hjj hj0M hnone hj0
      · push Not at hex
        exact ⟨M, fun jj hjj _ => hex jj hjj⟩
    have heq : ∀ jj < M, jj ≠ j0 → (x (pcLeaf N M k i jj)).getD false =
        (x (pcLeaf N M k' i jj)).getD false := by
      intro jj hjj hne
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hj0 jj hjj hne)
      rw [hc2_leaf_of_root C N M x hx i jj hi hjj c hc k hk,
        hc2_leaf_of_root C N M x hx i jj hi hjj c hc k' hk']
    have a1 := hc2_count_close _ _ j0 M heq
    have a2 := hc2_count_close _ _ j0 M (fun jj hjj hne => (heq jj hjj hne).symm)
    have b1 : (if j0 < M then 1 else 0) ≤ 1 := by split_ifs <;> omega
    exact ⟨hc2_max_close _ _ (le_trans a1 (Nat.add_le_add_left b1 _)),
      hc2_max_close _ _ (le_trans a2 (Nat.add_le_add_left b1 _))⟩
  · by_contra hne
    push Not at hne
    set i := (Fin.cast hIN j).val with hi_def
    have hi : i < N := (Fin.cast hIN j).isLt
    have hall : ∀ k < pcK N M, pcGood N M x k → x (pcV C N M i k) = some (!b) := by
      intro k hk hg
      rw [hlab k hk hg j]
      have := hne (pt k) ((hmem _).2 ⟨k, ⟨hk, hg⟩, rfl⟩)
      cases b <;> simpa using this
    have hcnt := hc2_cnt_all C N M x hx i (!b) hall
    have hu := hc2_sel_const C N M hN hM1 x hx i hi (!b) hcnt

    have hgc := hc2_good_card C N M x hx
    obtain ⟨_, _, a3, a4, a5⟩ := hc2_sel_arith N M 0 hN hM1 (by omega)
    obtain ⟨k, hk⟩ : ((Finset.range (pcK N M)).filter (fun k => pcGood N M x k)).Nonempty := by
      rw [← Finset.card_pos]; omega
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hpt : pt k j = max 1 (((List.range M).map (fun _ => !b)).count true) := by
      show max 1 _ = _
      congr 2
      apply List.map_congr_left
      intro jj hjj
      rw [List.mem_range] at hjj
      rw [hc2_leaf_of_root C N M x hx i jj hi hjj (!b) (hu jj hjj) k hk.1]
      rfl
    have hl := hne (pt k) ((hmem _).2 ⟨k, hk, rfl⟩)
    have hbd := hB.2 (pt k) (hbox k) j
    cases b
    · have : pt k j = I.w j := by
        rw [hpt, hIw]; simp; omega
      exact hl (hbd.2 this)
    · have : pt k j = 1 := by
        rw [hpt]; simp [List.count_replicate]
      exact hl (hbd.1 this)
  · obtain ⟨k, ⟨hk, _⟩, rfl⟩ := (hmem y).1 hy
    exact ⟨k, hk, rfl⟩

end ContiguousCake597.Approximate.HD

open ContiguousCake597.Approximate.HD in
theorem solution (C : ConstrSOSP.Circuit) (hC : C.WF) (N M : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M)
    (hn : C.n = N * M) (hN' : N ≤ C.n) (I : SSInst) (hIN : I.N = N) (hIw : ∀ i, I.w i = M)
    (hlam : ∀ bs : List Bool, bs.length = N * M → ∀ i : Fin N,
      (C.eval bs).getD i.val false = I.lab (fun j => unaryDec N M bs (Fin.cast hIN j)) (Fin.cast hIN.symm i))
    (hB : I.Boundary) (x : ℕ → Option Bool) (hx : KSat (pcNet C N M) x) :
    ∃ X : List (Fin I.N → ℕ), I.Sol X ∧
      ∀ y ∈ X, ∃ k < 3 * N * M * M, y = fun j => pcPoint N M x k (Fin.cast hIN j) :=
  pcNet_sound C hC N M hN hM hn hN' I hIN hIw hlam hB x hx
