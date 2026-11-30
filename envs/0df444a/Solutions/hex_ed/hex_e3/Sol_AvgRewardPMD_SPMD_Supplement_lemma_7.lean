-- Prove2me | solution 1 for AvgRewardPMD.SPMD.Supplement.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:56.17618+00:00
-- url     : https://prove2.me/submissions/edd8f65d-3a89-4ec4-a457-d0f10b5b6313

import Mathlib
import Definitions.hex_72.hex_e1.Def_AvgRewardPMD_SPMD_Setting
import Definitions.hex_f8.hex_48.Def_AvgRewardPMD_SPMD_Supplement_Actor

open AvgRewardPMD
open AvgRewardPMD.SPMD
open AvgRewardPMD.SPMD.Supplement

open FoundationsML.ReinforcementLearning

theorem solution {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (hmix : IsMixing P)
    (herg : IsErgodic P) :
    ∃ CP : ℝ, 0 < CP ∧ ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ < 1 ∧
      ∀ π : S → A → ℝ, IsPolicy π →
        ∀ ν : S → ℝ, MarkovMixing.IsStationary (stateMatrix P π) ν →
          (∀ s, 0 < ν s) ∧
          ∀ t : ℕ, 1 ≤ t → ∀ s : S,
            ∑ s', |((stateMatrix P π) ^ t) s s' - ν s'| ≤ CP * ϱ ^ t := by
              obtain ⟨tmix, hmix⟩ := hmix
              set Tn : ℕ := max tmix 1 with hTn
              have hTn1 : (1:ℝ) ≤ (Tn:ℝ) := by exact_mod_cast le_max_right tmix 1
              have hTpos : (0:ℝ) < (Tn:ℝ) := by linarith
              set ϱ : ℝ := 1 - 1 / (2 * (Tn:ℝ)) with hϱ
              have hϱhalf : 1/2 ≤ ϱ := by
                rw [hϱ]
                have : 1 / (2 * (Tn:ℝ)) ≤ 1/2 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                linarith
              have hϱlt : ϱ < 1 := by
                rw [hϱ]; have : 0 < 1 / (2 * (Tn:ℝ)) := by positivity
                linarith
              have hϱpos : 0 < ϱ := by linarith
              have hϱT : 1/2 ≤ ϱ ^ Tn := by
                have h := one_add_mul_le_pow (a := -(1 / (2 * (Tn:ℝ)))) (by
                  have : 1 / (2 * (Tn:ℝ)) ≤ 1/2 := by
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                  linarith) Tn
                have e : (1:ℝ) + (Tn:ℝ) * -(1 / (2 * (Tn:ℝ))) = 1/2 := by
                  field_simp; ring
                rw [e] at h
                have e2 : (1:ℝ) + -(1 / (2 * (Tn:ℝ))) = ϱ := by rw [hϱ]; ring
                rw [e2] at h; exact h
              refine ⟨4, by norm_num, ϱ, hϱpos, hϱlt, ?_⟩
              intro π hπ ν hν
              obtain ⟨ν0, hν0, t, ht1, httm, hq⟩ := hmix π hπ
              set M := stateMatrix P π with hM
              have hMnn : ∀ s s', 0 ≤ M s s' := by
                intro s s'
                simp only [hM, stateMatrix, Matrix.of_apply, InducedTransition]
                exact Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s'))
              have hMrow : ∀ s, ∑ s', M s s' = 1 := by
                intro s
                simp only [hM, stateMatrix, Matrix.of_apply, InducedTransition]
                rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum, (hP s _).2, mul_one]
                exact (hπ s).2
              have hpow_nn : ∀ n s s', 0 ≤ (M ^ n) s s' := by
                intro n
                induction n with
                | zero =>
                  intro s s'
                  simp only [pow_zero, Matrix.one_apply]
                  split_ifs <;> norm_num
                | succ n ih =>
                  intro s s'
                  rw [pow_succ, Matrix.mul_apply]
                  exact Finset.sum_nonneg (fun z _ => mul_nonneg (ih s z) (hMnn z s'))
              have hpow_row : ∀ n s, ∑ s', (M ^ n) s s' = 1 := by
                intro n
                induction n with
                | zero =>
                  intro s
                  simp [Matrix.one_apply]
                | succ n ih =>
                  intro s
                  simp_rw [pow_succ, Matrix.mul_apply]
                  rw [Finset.sum_comm]
                  simp_rw [← Finset.mul_sum, hMrow, mul_one]
                  exact ih s
              have hstat : ∀ μ : S → ℝ, MarkovMixing.IsStationary M μ →
                  ∀ n s', ∑ z, μ z * (M ^ n) z s' = μ s' := by
                intro μ hμ n
                induction n with
                | zero =>
                  intro s'
                  simp [Matrix.one_apply]
                | succ n ih =>
                  intro s'
                  simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
                  have := congrFun hμ.2 s'
                  simpa [Matrix.vecMul, dotProduct] using this
              set D : ℕ → S → ℝ := fun n s => ∑ s', |(M ^ n) s s' - ν0 s'| with hD
              have hDt : ∀ z, D t z ≤ 1/2 := by
                intro z
                have h := hq (Pi.single z 1) (single_mem_stdSimplex ℝ z)
                have e : ∀ s', ∑ s, (Pi.single z (1:ℝ) : S → ℝ) s * (M ^ t) s s' = (M ^ t) z s' := by
                  intro s'
                  rw [Finset.sum_eq_single z]
                  · simp
                  · intro b _ hb; simp [Pi.single_apply, hb]
                  · simp
                simp_rw [e] at h
                exact h
              have hD2 : ∀ n s, D n s ≤ 2 := by
                intro n s
                calc D n s ≤ ∑ s', ((M ^ n) s s' + ν0 s') := by
                      apply Finset.sum_le_sum; intro s' _
                      rw [abs_le]; constructor
                      · linarith [hpow_nn n s s', hν0.1.1 s']
                      · linarith [hpow_nn n s s', hν0.1.1 s']
                  _ = 2 := by rw [Finset.sum_add_distrib, hpow_row, hν0.1.2]; norm_num
              have hDnn : ∀ n s, 0 ≤ D n s := fun n s => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
              have G : ∀ d : S → ℝ, ∑ z, d z = 0 → ∀ m,
                  ∑ s', |∑ z, d z * (M ^ m) z s'| ≤ ∑ z, |d z| * D m z := by
                intro d hd m
                have e : ∀ s', ∑ z, d z * (M ^ m) z s' = ∑ z, d z * ((M ^ m) z s' - ν0 s') := by
                  intro s'
                  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]
                simp_rw [e]
                calc ∑ s', |∑ z, d z * ((M ^ m) z s' - ν0 s')|
                    ≤ ∑ s', ∑ z, |d z| * |(M ^ m) z s' - ν0 s'| := by
                      apply Finset.sum_le_sum; intro s' _
                      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                      simp_rw [abs_mul]; exact le_rfl
                  _ = ∑ z, |d z| * D m z := by
                      rw [Finset.sum_comm]; simp_rw [hD, Finset.mul_sum]
              have hkey : ∀ n m (b : ℝ), (∀ z, D m z ≤ b) → ∀ s, D (n + m) s ≤ D n s * b := by
                intro n m b hb s
                have h := G (fun z => (M ^ n) s z - ν0 z) (by
                  rw [Finset.sum_sub_distrib, hpow_row, hν0.1.2]; ring) m
                have e : ∀ s', ∑ z, ((M ^ n) s z - ν0 z) * (M ^ m) z s' = (M ^ (n + m)) s s' - ν0 s' := by
                  intro s'
                  rw [pow_add, Matrix.mul_apply]
                  simp_rw [sub_mul, Finset.sum_sub_distrib]
                  rw [hstat ν0 hν0 m s']
                simp_rw [e] at h
                calc D (n + m) s ≤ ∑ z, |(M ^ n) s z - ν0 z| * D m z := h
                  _ ≤ ∑ z, |(M ^ n) s z - ν0 z| * b := by
                      apply Finset.sum_le_sum; intro z _
                      exact mul_le_mul_of_nonneg_left (hb z) (abs_nonneg _)
                  _ = D n s * b := by rw [← Finset.sum_mul]
              have hgeo : ∀ k r s, D (t * k + r) s ≤ 2 * (1/2) ^ k := by
                intro k
                induction k with
                | zero => intro r s; simpa using hD2 r s
                | succ k ih =>
                  intro r s
                  have e : t * (k + 1) + r = (t * k + r) + t := by ring
                  rw [e]
                  calc D ((t * k + r) + t) s ≤ D (t * k + r) s * (1/2) := hkey _ _ _ hDt s
                    _ ≤ 2 * (1/2) ^ k * (1/2) := by
                        apply mul_le_mul_of_nonneg_right (ih r s); norm_num
                    _ = 2 * (1/2) ^ (k + 1) := by ring
              have huniq : ν = ν0 := by
                have h := G (fun z => ν z - ν0 z) (by
                  rw [Finset.sum_sub_distrib, hν.1.2, hν0.1.2]; ring) t
                have e : ∀ s', ∑ z, (ν z - ν0 z) * (M ^ t) z s' = ν s' - ν0 s' := by
                  intro s'
                  simp_rw [sub_mul, Finset.sum_sub_distrib]
                  rw [hstat ν hν t s', hstat ν0 hν0 t s']
                simp_rw [e] at h
                have h2 : ∑ z, |ν z - ν0 z| * D t z ≤ ∑ z, |ν z - ν0 z| * (1/2) := by
                  apply Finset.sum_le_sum; intro z _
                  exact mul_le_mul_of_nonneg_left (hDt z) (abs_nonneg _)
                rw [← Finset.sum_mul] at h2
                have h3 : ∑ z, |ν z - ν0 z| ≤ 0 := by linarith
                have h4 : ∑ z, |ν z - ν0 z| = 0 :=
                  le_antisymm h3 (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
                rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)] at h4
                funext z
                have := h4 z (Finset.mem_univ z)
                rw [abs_eq_zero, sub_eq_zero] at this
                exact this
              subst huniq
              constructor
              · intro y
                obtain ⟨x, hx⟩ : ∃ x, 0 < ν x := by
                  by_contra hc
                  push_neg at hc
                  have : ∑ x, ν x = 0 :=
                    Finset.sum_eq_zero (fun x _ => le_antisymm (hc x) (hν.1.1 x))
                  rw [hν.1.2] at this; norm_num at this
                obtain ⟨n, hn⟩ := (herg π hπ).1 x y
                rw [← hstat ν hν n y]
                calc 0 < ν x * (M ^ n) x y := mul_pos hx hn
                  _ ≤ ∑ z, ν z * (M ^ n) z y :=
                      Finset.single_le_sum (f := fun z => ν z * (M ^ n) z y)
                        (fun z _ => mul_nonneg (hν.1.1 z) (hpow_nn n z y)) (Finset.mem_univ x)
              · intro n hn s
                have ht0 : 0 < t := ht1
                have hdm := Nat.div_add_mod n t
                have hlt : n < t * (n / t + 1) := Nat.lt_mul_div_succ n ht0
                have hb := hgeo (n / t) (n % t) s
                rw [hdm] at hb
                show D n s ≤ 4 * ϱ ^ n
                have htT : t ≤ Tn := le_trans httm (le_max_left _ _)
                have hle : n ≤ Tn * (n / t + 1) :=
                  le_trans hlt.le (Nat.mul_le_mul_right _ htT)
                have h1 : ϱ ^ (Tn * (n / t + 1)) ≤ ϱ ^ n :=
                  pow_le_pow_of_le_one hϱpos.le hϱlt.le hle
                have h2 : (1/2 : ℝ) ^ (n / t + 1) ≤ ϱ ^ (Tn * (n / t + 1)) := by
                  rw [pow_mul]
                  exact pow_le_pow_left₀ (by norm_num) hϱT _
                have h3 : 2 * (1/2 : ℝ) ^ (n / t) = 4 * (1/2) ^ (n / t + 1) := by ring
                linarith
