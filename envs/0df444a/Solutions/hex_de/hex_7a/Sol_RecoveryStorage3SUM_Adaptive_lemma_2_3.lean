-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:39:41.625121+00:00
-- url     : https://prove2.me/submissions/ce83a62b-f7be-4553-9c60-90bb3958a798

import Mathlib
import Theorems.hex_ca.hex_4c.Thm_RecoveryStorage3SUM_FN_fn_ram
import Theorems.hex_fa.hex_eb.Thm_RecoveryStorage3SUM_FN_fn_query_prob
import Theorems.hex_31.hex_5d.Thm_RecoveryStorage3SUM_Adaptive_coin_bridge

set_option autoImplicit false

namespace RS3_L23
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN

lemma rainbowQuery_congr (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr dr' : ℕ → ℕ)
    (h : ∀ i < pr.ell * blockLen pr, dr i = dr' i) (y : ℕ) :
    rainbowQuery N f pr dr y = rainbowQuery N f pr dr' y := by
  unfold rainbowQuery
  congr 1
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  have hs : starts pr dr i = starts pr dr' i := by
    funext u
    unfold starts
    apply h
    have hu := u.2
    have : (i + 1) * blockLen pr ≤ pr.ell * blockLen pr := Nat.mul_le_mul_right _ hi
    unfold blockLen at this ⊢
    nlinarith
  have hh : hashes pr dr i = hashes pr dr' i := by
    funext j
    unfold hashes
    have hj := j.2
    have : (i + 1) * blockLen pr ≤ pr.ell * blockLen pr := Nat.mul_le_mul_right _ hi
    unfold blockLen at this
    rw [h, h]
    · unfold blockLen; nlinarith
    · unfold blockLen; nlinarith
  rw [hs, hh]

lemma fnQuery_congr (N T D : ℕ) (f : ℕ → ℕ) (dr dr' : ℕ → ℕ)
    (h : ∀ i < numCoins (params N T D f), dr i = dr' i) (y : ℕ) :
    fnQuery N T D f dr y = fnQuery N T D f dr' y := by
  unfold fnQuery
  split_ifs with hr
  · apply rainbowQuery_congr
    intro i hi
    apply h
    unfold numCoins
    rw [if_pos hr]
    exact hi
  · rfl

end RS3_L23

open MatroidSensOracle in
open RecoveryStorage3SUM.Adaptive in
theorem solution (d : ℝ) (_hd : 0 < d) :
    ∃ (b e : ℕ) (C : ℝ) (P Q : List OInstr), 0 < b ∧ 0 < C ∧ OCoinFree Q ∧
      ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
        let w := wordWidth b N
        let S : ℝ := C * Real.log ((N : ℝ) + 2) ^ e *
          Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ))
        let TP : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + S)⌉₊
        let TQ : ℕ := ⌈C * Real.log ((N : ℝ) + 2) ^ e * (T : ℝ)⌉₊
        (∀ ω : Coins, ∃ mP, oexec N f P ω TP 0 0 (loadWords w [(N : ℤ), (T : ℤ)]) = some mP ∧
          (storedLength mP : ℝ) ≤ S) ∧
        coinLaw {ω : Coins | ¬ ∃ mP, oexec N f P ω TP 0 0 (loadWords w [(N : ℤ), (T : ℤ)]) = some mP ∧
            ∀ y < N, ∀ ω' : Coins, ∃ m,
              oexec N f Q ω' TQ 0 0 (queryMemory w mP [(y : ℤ)]) = some m ∧
                InvertsAt N f y (decodeAnswer m)} ≤
          ENNReal.ofReal (((N : ℝ) + 2) ^ (-d)) := by
  set D : ℕ := ⌈d⌉₊ + 1 with hDdef
  have hD : 1 ≤ D := by omega
  have hdD : d + 1 ≤ (D : ℝ) := by
    rw [hDdef]; push_cast; linarith [Nat.le_ceil d]
  obtain ⟨b, e, C, P, Q, hb, hC, hQ, h⟩ := RecoveryStorage3SUM.FN.fn_ram D hD
  refine ⟨b, e, C, P, Q, hb, hC, hQ, ?_⟩
  intro N T f hN hT hTN hf
  have hrun := h N T f hN hT hTN hf
  simp only at hrun ⊢
  refine ⟨fun ω => ?_, ?_⟩
  · obtain ⟨mP, h1, h2, _⟩ := hrun ω
    exact ⟨mP, h1, h2⟩
  · set pr := RecoveryStorage3SUM.FN.params N T D f with hpr
    set K := RecoveryStorage3SUM.FN.numCoins pr with hK
    have hP : 0 < pr.P := by
      have := (Nat.find_spec (Nat.exists_infinite_primes N)).2.pos
      simpa [hpr, RecoveryStorage3SUM.FN.params, RecoveryStorage3SUM.FN.primeAbove] using this
    let Ev : (Fin K → ℕ) → Prop := fun v => ∃ y < N, ¬ InvertsAt N f y
      (RecoveryStorage3SUM.FN.fnQuery N T D f (fun i => if hi : i < K then v ⟨i, hi⟩ else 0) y)
    have hsub : {ω : Coins | ¬ ∃ mP, oexec N f P ω
          ⌈C * Real.log ((N : ℝ) + 2) ^ e * ((N : ℝ) + C * Real.log ((N : ℝ) + 2) ^ e *
            Real.sqrt ((N : ℝ) ^ 3 * collisionProb N f / (T : ℝ)))⌉₊ 0 0
          (loadWords (wordWidth b N) [(N : ℤ), (T : ℤ)]) = some mP ∧
            ∀ y < N, ∀ ω' : Coins, ∃ m,
              oexec N f Q ω' ⌈C * Real.log ((N : ℝ) + 2) ^ e * (T : ℝ)⌉₊ 0 0
                (queryMemory (wordWidth b N) mP [(y : ℤ)]) = some m ∧
                InvertsAt N f y (decodeAnswer m)} ⊆
        {ω : Coins | Ev (fun i => draw (ω i) pr.P)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hne
      apply hω
      obtain ⟨mP, h1, _, h3⟩ := hrun ω
      refine ⟨mP, h1, fun y hy ω' => ?_⟩
      obtain ⟨m, hm1, hm2⟩ := h3 y hy ω'
      refine ⟨m, hm1, ?_⟩
      rw [hm2]
      have hloc : RecoveryStorage3SUM.FN.fnQuery N T D f (fun i => draw (ω i) pr.P) y =
          RecoveryStorage3SUM.FN.fnQuery N T D f
            (fun i => if hi : i < K then (fun i : Fin K => draw (ω i) pr.P) ⟨i, hi⟩ else 0) y := by
        apply RS3_L23.fnQuery_congr
        intro i hi
        simp [hK, hpr, hi]
      rw [hloc]
      by_contra hbad
      exact hne ⟨y, hy, hbad⟩
    calc coinLaw _ ≤ coinLaw {ω : Coins | Ev (fun i => draw (ω i) pr.P)} := MeasureTheory.measure_mono hsub
      _ = ENNReal.ofReal (unifProb (Fintype.piFinset fun _ : Fin K => Finset.range pr.P) Ev) :=
          coin_bridge K (fun _ => pr.P) (fun _ => hP) Ev
      _ ≤ ENNReal.ofReal (((N : ℝ) + 2) ^ (-d)) := by
          apply ENNReal.ofReal_le_ofReal
          exact RecoveryStorage3SUM.FN.fn_query_prob N T D f d hN hf hdD
