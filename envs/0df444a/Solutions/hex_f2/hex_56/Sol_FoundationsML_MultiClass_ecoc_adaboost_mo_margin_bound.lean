-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_adaboost_mo_margin_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:36:45.802313+00:00
-- url     : https://prove2.me/submissions/346a01d6-2d71-494d-931a-d883180a0007

import Theorems.hex_07.hex_0b.Thm_FoundationsML_MultiClass_adaboost_mh_distribution_eq_gradient_weights

open FoundationsML.Boosting FoundationsML.MultiClass

/-- total exponential loss of AdaBoost.MH after `t` rounds equals `m k ∏ Z_s` -/
lemma mo_W {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (Y : Fin m → Fin k → ℝ) (hY : ∀ i l, Y i l = 1 ∨ Y i l = -1)
    (T : ℕ) (h : ℕ → X × Fin k → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hweak : ∀ t < T, 0 < MHEpsilon S Y h t ∧ MHEpsilon S Y h t < 1 / 2) :
    ∀ t ≤ T, ∑ q : Fin m × Fin k, Real.exp (-(Y q.1 q.2 * MHEnsemble S Y h t (S q.1, q.2))) =
      (m : ℝ) * k * ∏ s ∈ Finset.range t, AdaBoostNormalizer (MHEpsilon S Y h s) := by
  have hne : ∀ t < T, MHEpsilon S Y h t ≠ 0 ∧ MHEpsilon S Y h t ≠ 1 := fun t ht =>
    ⟨(hweak t ht).1.ne', by linarith [(hweak t ht).2]⟩
  have hD := adaboost_mh_distribution_eq_gradient_weights hm hk S Y hY T h hh hne
  intro t
  induction t with
  | zero =>
    intro _
    simp [MHEnsemble, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  | succ t ih =>
    intro ht
    have htT : t < T := by omega
    have ih' := ih (by omega)
    set D := MHDist S Y h t with hDdef
    set F : ℝ := ∑ q' : Fin m × Fin k,
      Real.exp (-(Y q'.1 q'.2 * MHEnsemble S Y h t (S q'.1, q'.2))) with hF
    have hFpos : 0 < F := by
      have : Nonempty (Fin m × Fin k) := ⟨(⟨0, hm⟩, ⟨0, hk⟩)⟩
      exact Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
    have hDq : ∀ q, D q = Real.exp (-(Y q.1 q.2 * MHEnsemble S Y h t (S q.1, q.2))) / F :=
      hD t (by omega)
    have hD1 : ∑ q, D q = 1 := by
      simp only [hDq, ← Finset.sum_div]; exact div_self hFpos.ne'
    set ε := ∑ q : Fin m × Fin k, D q * (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1) with hε
    have hε' : ε = MHEpsilon S Y h t := rfl
    have hεpos : 0 < ε := hε' ▸ (hweak t htT).1
    have hεlt : ε < 1 := by have := (hweak t htT).2; rw [← hε'] at this; linarith
    set α := AdaBoostAlpha ε with hα
    have hens : ∀ q : Fin m × Fin k, Y q.1 q.2 * MHEnsemble S Y h (t + 1) (S q.1, q.2) =
        Y q.1 q.2 * MHEnsemble S Y h t (S q.1, q.2) + α * (Y q.1 q.2 * h t (S q.1, q.2)) := by
      intro q
      simp only [MHEnsemble, Finset.sum_range_succ]
      rw [← hε']
      ring
    have hsplit : ∀ q : Fin m × Fin k, Real.exp (-α * (Y q.1 q.2 * h t (S q.1, q.2))) =
        (if h t (S q.1, q.2) = Y q.1 q.2 then Real.exp (-α) else Real.exp α) := by
      intro q
      rcases hY q.1 q.2 with h1 | h1 <;> rcases hh t htT (S q.1, q.2) with h2 | h2 <;>
        simp [h1, h2] <;> norm_num
    have hea : Real.exp (-α) = Real.sqrt (ε / (1 - ε)) := by
      have : -α = Real.log (ε / (1 - ε)) / 2 := by
        rw [hα, AdaBoostAlpha, show ε / (1 - ε) = ((1 - ε) / ε)⁻¹ by rw [inv_div], Real.log_inv]
        ring
      rw [this, ← Real.log_sqrt (div_pos hεpos (by linarith)).le,
        Real.exp_log (Real.sqrt_pos.2 (div_pos hεpos (by linarith)))]
    have heb : Real.exp α = Real.sqrt ((1 - ε) / ε) := by
      have : α = Real.log ((1 - ε) / ε) / 2 := by rw [hα, AdaBoostAlpha]; ring
      rw [this, ← Real.log_sqrt (div_pos (by linarith) hεpos).le,
        Real.exp_log (Real.sqrt_pos.2 (div_pos (by linarith) hεpos))]
    have hZ : ∑ q, D q * Real.exp (-α * (Y q.1 q.2 * h t (S q.1, q.2))) =
        AdaBoostNormalizer ε := by
      have e1 : ∀ q : Fin m × Fin k, D q * Real.exp (-α * (Y q.1 q.2 * h t (S q.1, q.2))) =
          Real.exp (-α) * D q + (Real.exp α - Real.exp (-α)) *
            (D q * (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1)) := by
        intro q; rw [hsplit]; split_ifs <;> ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, hD1, ← hε]
      rw [hea, heb, AdaBoostNormalizer, Real.sqrt_div' _ (by linarith : (0:ℝ) ≤ 1 - ε),
        Real.sqrt_div' _ hεpos.le, Real.sqrt_mul hεpos.le]
      have hs1 := Real.sqrt_pos.2 hεpos
      have hs2 := Real.sqrt_pos.2 (by linarith : (0:ℝ) < 1 - ε)
      field_simp
      rw [Real.sq_sqrt hεpos.le, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - ε)]
      ring_nf
      try rw [Real.sq_sqrt hεpos.le, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - ε)]
      try ring
    have hFnew : ∑ q' : Fin m × Fin k,
        Real.exp (-(Y q'.1 q'.2 * MHEnsemble S Y h (t + 1) (S q'.1, q'.2))) =
        F * AdaBoostNormalizer ε := by
      rw [← hZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [hens, hDq q', neg_add, Real.exp_add]
      field_simp
    rw [hFnew, ih', Finset.prod_range_succ, ← hε']
    ring

lemma mo_factor (ε θ : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    AdaBoostNormalizer ε * Real.exp (θ * AdaBoostAlpha ε) =
      2 * Real.sqrt (ε ^ (1 - θ) * (1 - ε) ^ (1 + θ)) := by
  have h1' : 0 < 1 - ε := by linarith
  have hsq : ∀ x : ℝ, 0 < x → Real.sqrt x = Real.exp (Real.log x / 2) := by
    intro x hx
    rw [← Real.log_sqrt hx.le, Real.exp_log (Real.sqrt_pos.2 hx)]
  rw [AdaBoostNormalizer, AdaBoostAlpha, hsq _ (mul_pos h0 h1'),
    hsq _ (mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos h1' _)),
    Real.log_mul h0.ne' h1'.ne', Real.log_mul (Real.rpow_pos_of_pos h0 _).ne'
      (Real.rpow_pos_of_pos h1' _).ne', Real.log_rpow h0, Real.log_rpow h1',
    Real.log_div h1'.ne' h0.ne', mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem solution {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m ℓ : ℕ}
    (hm : 0 < m) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, M r s = 1 ∨ M r s = -1)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (S : Fin m → X) (y : Fin m → Y)
    (T : ℕ) (hT : 0 < T) (h : ℕ → X × Fin ℓ → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hweak : ∀ t < T, 0 < MHEpsilon S (fun i s => M (y i) s) h t ∧
      MHEpsilon S (fun i s => M (y i) s) h t < 1 / 2)
    (θ : ℝ) :
    ((Finset.univ.filter fun i : Fin m =>
        (1 / 2) * (-(1 / ∑ t ∈ Finset.range T, AdaBoostAlpha
            (MHEpsilon S (fun i s => M (y i) s) h t)) *
          Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(M (y i) s *
            MHEnsemble S (fun i s => M (y i) s) h T (S i, s)))) -
          (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / ∑ t ∈ Finset.range T, AdaBoostAlpha
                (MHEpsilon S (fun i s => M (y i) s) h t)) *
              Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(M r s *
                MHEnsemble S (fun i s => M (y i) s) h T (S i, s)))))) ≤ θ).card : ℝ) / m ≤
      ((ℓ : ℝ) / ρ) * (2 ^ T * ∏ t ∈ Finset.range T,
        Real.sqrt ((MHEpsilon S (fun i s => M (y i) s) h t) ^ (1 - θ) *
          (1 - MHEpsilon S (fun i s => M (y i) s) h t) ^ (1 + θ))) := by
  set Yc : Fin m → Fin ℓ → ℝ := fun i s => M (y i) s with hYc
  set F := MHEnsemble S Yc h T with hFdef
  set ε : ℕ → ℝ := fun t => MHEpsilon S Yc h t with hεdef
  set A := ∑ t ∈ Finset.range T, AdaBoostAlpha (ε t) with hA
  have hεb : ∀ t < T, 0 < ε t ∧ ε t < 1 / 2 := hweak
  have hαpos : ∀ t < T, 0 < AdaBoostAlpha (ε t) := by
    intro t ht
    obtain ⟨h0, h1⟩ := hεb t ht
    rw [AdaBoostAlpha]
    apply mul_pos (by norm_num)
    apply Real.log_pos
    rw [lt_div_iff₀ h0]; linarith
  have hApos : 0 < A := Finset.sum_pos (fun t ht => hαpos t (Finset.mem_range.1 ht))
    ⟨0, Finset.mem_range.2 hT⟩
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- per-example inequality
  set E : Y → Fin m → ℝ := fun r i => ∑ s, Real.exp (-(M r s * F (S i, s))) with hE
  have hEpos : ∀ r i, 0 < E r i := fun r i =>
    Finset.sum_pos (fun s _ => Real.exp_pos _) ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have hpt : ∀ i, (1 / 2) * (-(1 / A) * Real.log ((1 / (ℓ : ℝ)) * E (y i) i) -
      (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
        (fun r => -(1 / A) * Real.log ((1 / (ℓ : ℝ)) * E r i))) ≤ θ →
      ρ ≤ ∑ s, Real.exp (-(M (y i) s * F (S i, s)) + θ * A) := by
    intro i hi
    obtain ⟨r, hr, hrM⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nontrivial.erase_nonempty
      (a := y i)) (fun r => -(1 / A) * Real.log ((1 / (ℓ : ℝ)) * E r i))
    rw [hrM] at hi
    have hry : r ≠ y i := Finset.ne_of_mem_erase hr
    have hlog : Real.log ((1 / (ℓ : ℝ)) * E r i) - Real.log ((1 / (ℓ : ℝ)) * E (y i) i) ≤
        2 * θ * A := by
      have : (1 / A) * (Real.log ((1 / (ℓ : ℝ)) * E r i) -
          Real.log ((1 / (ℓ : ℝ)) * E (y i) i)) ≤ 2 * θ := by nlinarith
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hApos] at this
      linarith
    have hEr : E r i ≤ Real.exp (2 * θ * A) * E (y i) i := by
      have h1 : 0 < (1 / (ℓ : ℝ)) * E r i := mul_pos (by positivity) (hEpos r i)
      have h2 : 0 < (1 / (ℓ : ℝ)) * E (y i) i := mul_pos (by positivity) (hEpos _ i)
      have := Real.exp_le_exp.2 (by linarith : Real.log ((1 / (ℓ : ℝ)) * E r i) ≤
        2 * θ * A + Real.log ((1 / (ℓ : ℝ)) * E (y i) i))
      rw [Real.exp_log h1, Real.exp_add, Real.exp_log h2] at this
      have h3 : (1 / (ℓ : ℝ)) * E r i ≤ (1 / (ℓ : ℝ)) * (Real.exp (2 * θ * A) * E (y i) i) := by
        linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have hcol : ∀ s, (1 - M (y i) s * M r s) ≤
        Real.exp (-(M (y i) s * F (S i, s)) + θ * A) +
          Real.exp (-(M r s * F (S i, s)) - θ * A) := by
      intro s
      have hp1 := Real.exp_pos (-(M (y i) s * F (S i, s)) + θ * A)
      have hp2 := Real.exp_pos (-(M r s * F (S i, s)) - θ * A)
      rcases hM (y i) s with h1 | h1 <;> rcases hM r s with h2 | h2 <;> rw [h1, h2]
      · norm_num; positivity
      · have a1 := Real.add_one_le_exp (-(1 * F (S i, s)) + θ * A)
        have a2 := Real.add_one_le_exp (-(-1 * F (S i, s)) - θ * A)
        norm_num at a1 a2 ⊢; linarith
      · have a1 := Real.add_one_le_exp (-(-1 * F (S i, s)) + θ * A)
        have a2 := Real.add_one_le_exp (-(1 * F (S i, s)) - θ * A)
        norm_num at a1 a2 ⊢; linarith
      · norm_num; positivity
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hcol s
    rw [Finset.sum_add_distrib] at hsum
    have hu : ∑ s, Real.exp (-(M (y i) s * F (S i, s)) + θ * A) =
        Real.exp (θ * A) * E (y i) i := by
      simp only [hE, Finset.mul_sum, Real.exp_add]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hv : ∑ s, Real.exp (-(M r s * F (S i, s)) - θ * A) =
        Real.exp (-(θ * A)) * E r i := by
      simp only [hE, Finset.mul_sum, sub_eq_add_neg, Real.exp_add]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hvle : Real.exp (-(θ * A)) * E r i ≤ Real.exp (θ * A) * E (y i) i := by
      calc Real.exp (-(θ * A)) * E r i ≤ Real.exp (-(θ * A)) *
            (Real.exp (2 * θ * A) * E (y i) i) :=
            mul_le_mul_of_nonneg_left hEr (Real.exp_pos _).le
        _ = Real.exp (θ * A) * E (y i) i := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hD := hρ (y i) r (Ne.symm hry)
    have h2 : ∑ s, (1 - M (y i) s * M r s) = 2 * ∑ s, (1 - M (y i) s * M r s) / 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    linarith
  -- sum over the sample
  set bad := Finset.univ.filter fun i : Fin m =>
    (1 / 2) * (-(1 / A) * Real.log ((1 / (ℓ : ℝ)) * E (y i) i) -
      (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
        (fun r => -(1 / A) * Real.log ((1 / (ℓ : ℝ)) * E r i))) ≤ θ with hbad
  have hcount : (bad.card : ℝ) * ρ ≤
      Real.exp (θ * A) * ∑ q : Fin m × Fin ℓ, Real.exp (-(Yc q.1 q.2 * F (S q.1, q.2))) := by
    calc (bad.card : ℝ) * ρ = ∑ i ∈ bad, ρ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, ∑ s, Real.exp (-(M (y i) s * F (S i, s)) + θ * A) :=
          Finset.sum_le_sum fun i hi => hpt i (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i, ∑ s, Real.exp (-(M (y i) s * F (S i, s)) + θ * A) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => Finset.sum_nonneg fun s _ => (Real.exp_pos _).le
      _ = Real.exp (θ * A) * ∑ q : Fin m × Fin ℓ, Real.exp (-(Yc q.1 q.2 * F (S q.1, q.2))) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum (s := Finset.univ)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum (s := Finset.univ)]
          exact Finset.sum_congr rfl fun s _ => by simp only [hYc, Real.exp_add]; ring
  have hYc : ∀ i s, Yc i s = 1 ∨ Yc i s = -1 := fun i s => hM _ _
  have hW := mo_W hm hℓ S Yc hYc T h hh hweak T le_rfl
  rw [← hFdef] at hW
  rw [hW] at hcount
  have hprod : Real.exp (θ * A) * ∏ t ∈ Finset.range T, AdaBoostNormalizer (ε t) =
      2 ^ T * ∏ t ∈ Finset.range T, Real.sqrt ((ε t) ^ (1 - θ) * (1 - ε t) ^ (1 + θ)) := by
    rw [hA, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib,
      show (2:ℝ) ^ T = ∏ _t ∈ Finset.range T, (2:ℝ) by rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht => ?_
    obtain ⟨h0, h1⟩ := hεb t (Finset.mem_range.1 ht)
    rw [mul_comm, mo_factor (ε t) θ h0 (by linarith)]
  change (bad.card : ℝ) / m ≤ _
  rw [div_le_iff₀ hmR]
  have : (bad.card : ℝ) ≤ Real.exp (θ * A) * ((m : ℝ) * ℓ *
      ∏ t ∈ Finset.range T, AdaBoostNormalizer (MHEpsilon S Yc h t)) / ρ := by
    rw [le_div_iff₀ hρpos]; exact hcount
  have e2 : Real.exp (θ * A) * ((m : ℝ) * ℓ *
      ∏ t ∈ Finset.range T, AdaBoostNormalizer (MHEpsilon S Yc h t)) / ρ =
      (ℓ : ℝ) / ρ * (Real.exp (θ * A) * ∏ t ∈ Finset.range T, AdaBoostNormalizer (ε t)) * m := by
    simp only [hεdef]; field_simp
  rw [e2, hprod] at this
  exact this
