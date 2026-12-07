-- Prove2me | solution 1 for GamblersFallacy.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:34:20.552489+00:00
-- url     : https://prove2.me/submissions/0093aead-44bb-4613-9917-1e71f9b14f5f

import Mathlib
import Definitions.hex_2f.hex_95.Def_GamblersFallacy_Supplement_CPUGS
import Definitions.hex_f5.hex_73.Def_GamblersFallacy_Supplement_DiscreteSBS

open GamblersFallacy
open GamblersFallacy.Supplement

open MeasureTheory ProbabilityTheory

/-- **Theorem 4 (corrected: truncated-cycle holding term) — the expected CPUGS of the SBS policy
under discrete demand.**
S. Bi, L. He, C.-P. Teo, *Taming the Long Tail: The Gambler's Fallacy in Intermittent Demand
Management*, MSOM (2023), doi:10.1287/msom.2023.1217, Theorem 4, p.21 (proof EC.2.4,
pp.ec5–ec6): "Starting from an initial state after a nonzero demand, over a finite horizon of n
periods, the expected CPUGS can be expressed by the cycle cost with the biased estimates p̃_kj(n),
E[C(π^sd)] = Σ_{j∈[J]} Σ_{k∈[K]} p̃_kj(n) (Σ_{ℓ=1}^{j−1} hS_ℓ + h(S_j − k)⁺ + b(k − S_j)⁺)/k." (3)

Let the cycles `(Z_t, Y_t)`, `t ≥ 1`, be i.i.d. with the joint law `p_kj` of size and
inter-arrival time, let `h, b ≥ 0` and `S_j ≥ 0` for `j ∈ [J]`, and `n ≥ 1`. Then
`E[CPUGS] = Σ_{j∈[J]} Σ_{k∈[K]} p̃_kj(n) C_kj / k + E[truncated-cycle holding term]`.

**Correction.** The printed (3) has no second summand. A truncated last cycle (no demand at `n`)
costs `h Σ_{ℓ ≤ n − (Z₁+⋯+Z_τ)} S_ℓ`, which `C_tail` includes by the definition on p.20 but which
no `p̃_kj(n)` term carries. Counterexample to (3): `n = 1`, `J = 2`, `K = 1`,
`p₁₁ = p₁₂ = 1/2`, `h = b = 1`, `S₁ = S₂ = 1` gives CPUGS `1/2` against `0` on the right.

**Formalization Note.** The demand process is given on an arbitrary probability space; `(Z t, Y t)`
for `t ≥ 1` are independent with law `D.cycleLaw`; expectations are lower Lebesgue integrals
(`ℝ≥0∞`), so no integrability hypothesis is needed. The monotonicity `S_{j−1} ≤ S_j` of the SBS
levels is not needed and not assumed. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : JointDemandLaw) (Z : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (hZ : ∀ t, Measurable (Z t)) (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun (fun t ω => (Z (t + 1) ω, Y (t + 1) ω)) P)
    (hlaw : ∀ t, 1 ≤ t → P.map (fun ω => (Z t ω, Y t ω)) = D.cycleLaw)
    (h b : ℝ) (hh : 0 ≤ h) (hb : 0 ≤ b) (S : ℕ → ℝ) (hS : ∀ l ∈ Finset.Icc 1 D.J, 0 ≤ S l)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ ω, ENNReal.ofReal (cpugs h b S Z Y n ω) ∂P =
      (∑ j ∈ Finset.Icc 1 D.J, ∑ k ∈ Finset.Icc 1 D.K,
        biasedJointWeight P Z Y n k j * ENNReal.ofReal (sbsCycleCost h b S k j / k)) +
      ∫⁻ ω, ENNReal.ofReal (truncatedHolding h S Z Y n ω) ∂P := by
        have hA : ∀ t, Measurable (arrivalTime Z t) := by
          intro t
          unfold arrivalTime
          exact Finset.measurable_sum _ (fun s _ => hZ s)
        have hτ : Measurable (lastCycle Z n) := by
          have key : ∀ m, Measurable (fun ω => Nat.findGreatest (fun t => arrivalTime Z t ω ≤ n - 1) m) := by
            intro m
            induction m with
            | zero => simp only [Nat.findGreatest_zero]; exact measurable_const
            | succ m ih =>
              simp only [Nat.findGreatest_succ]
              exact Measurable.ite (measurableSet_le (hA _) measurable_const) measurable_const ih
          exact key n
        have hcomp : ∀ {β : Type} [MeasurableSpace β] (F : ℕ → Ω → β), (∀ m, Measurable (F m)) →
            ∀ (σ : Ω → ℕ), Measurable σ → Measurable (fun ω => F (σ ω) ω) := by
          intro β _ F hF σ hσ
          have : Measurable (fun p : Ω × ℕ => F p.2 p.1) :=
            measurable_from_prod_countable_left (fun m => hF m)
          exact this.comp (measurable_id.prodMk hσ)
        have hX : Measurable (demandAtHorizon Z Y n) := by
          have := hcomp (fun m ω => if arrivalTime Z (m+1) ω = n then Y (m+1) ω else 0)
            (fun m => Measurable.ite (measurableSet_eq_fun (hA _) measurable_const) (hY _) measurable_const)
            _ hτ
          exact this
        have hZ1 : Measurable (fun ω => Z (lastCycle Z n ω + 1) ω) :=
          hcomp (fun m ω => Z (m+1) ω) (fun m => hZ _) _ hτ
        have hAτ : Measurable (fun ω => arrivalTime Z (lastCycle Z n ω) ω) :=
          hcomp (fun m ω => arrivalTime Z m ω) (fun m => hA _) _ hτ
        have hmeas : ∀ j k : ℕ, Measurable (fun ω => ENNReal.ofReal
          ((∑ t ∈ Finset.Icc 1 (lastCycle Z n ω),
              (if Z t ω = j ∧ Y t ω = k then (1 : ℝ) else 0) /
                (((∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω) +
                    max 1 (demandAtHorizon Z Y n ω) + k) / k)) +
            (if arrivalTime Z (lastCycle Z n ω) ω + j = n ∧ Z (lastCycle Z n ω + 1) ω = j ∧
                demandAtHorizon Z Y n ω = k then (1 : ℝ) else 0) /
              (((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + k) / k))) := by
          intro j k
          apply Measurable.ennreal_ofReal
          apply Measurable.add
          · refine hcomp (fun m ω => ∑ t ∈ Finset.Icc 1 m,
              (if Z t ω = j ∧ Y t ω = k then (1 : ℝ) else 0) /
                (((∑ s ∈ (Finset.Icc 1 m).erase t, Y s ω) +
                    max 1 (demandAtHorizon Z Y n ω) + k) / k)) ?_ _ hτ
            intro m
            refine Finset.measurable_sum _ (fun t _ => ?_)
            refine Measurable.div ?_ ?_
            · exact Measurable.ite (((measurableSet_eq_fun (hZ t) measurable_const)).inter
                (measurableSet_eq_fun (hY t) measurable_const)) measurable_const measurable_const
            · refine Measurable.div_const (Measurable.add_const (Measurable.add ?_ (measurable_const.max hX)) _) _
              exact Finset.measurable_sum _ (fun s _ => hY s)
          · refine Measurable.div ?_ ?_
            · exact Measurable.ite ((measurableSet_eq_fun (hAτ.add_const _) measurable_const).inter
                ((measurableSet_eq_fun hZ1 measurable_const).inter
                (measurableSet_eq_fun hX measurable_const))) measurable_const measurable_const
            · refine Measurable.div_const (Measurable.add_const ?_ _) _
              exact hcomp (fun m ω => ∑ s ∈ Finset.Icc 1 m, Y s ω) (fun m => Finset.measurable_sum _ (fun s _ => hY s)) _ hτ
        have hgood : ∀ᵐ ω ∂P, ∀ t, 1 ≤ t → Z t ω ∈ Finset.Icc 1 D.J ∧
            ∃ k ∈ Finset.Icc 1 D.K, Y t ω = (k : ℝ) := by
          rw [ae_all_iff]
          intro t
          by_cases ht : 1 ≤ t
          · have hm : AEMeasurable (fun ω => (Z t ω, Y t ω)) P := ((hZ t).prodMk (hY t)).aemeasurable
            have h2 : ∀ᵐ y ∂(P.map (fun ω => (Z t ω, Y t ω))), y.1 ∈ Finset.Icc 1 D.J ∧
                ∃ k ∈ Finset.Icc 1 D.K, y.2 = (k : ℝ) := by
              rw [hlaw t ht, ae_iff]
              unfold JointDemandLaw.cycleLaw
              rw [Measure.coe_finset_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero (fun k hk => ?_)
              rw [Measure.coe_finset_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero (fun j hj => ?_)
              rw [Measure.smul_apply, Measure.dirac_apply]
              have : ((j, (k:ℝ)) : ℕ × ℝ) ∉ {a : ℕ × ℝ | ¬(a.1 ∈ Finset.Icc 1 D.J ∧
                  ∃ k ∈ Finset.Icc 1 D.K, a.2 = (k : ℝ))} := by
                simp only [Set.mem_setOf_eq, not_not]
                exact ⟨hj, k, hk, rfl⟩
              rw [Set.indicator_of_notMem this]
              simp
            filter_upwards [ae_of_ae_map hm h2] with ω hω
            intro _
            exact hω
          · exact Filter.Eventually.of_forall (fun ω h => absurd h ht)
        obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ → Ω → ℝ, ∀ j k ω, F j k ω =
          ((∑ t ∈ Finset.Icc 1 (lastCycle Z n ω),
              (if Z t ω = j ∧ Y t ω = k then (1 : ℝ) else 0) /
                (((∑ s ∈ (Finset.Icc 1 (lastCycle Z n ω)).erase t, Y s ω) +
                    max 1 (demandAtHorizon Z Y n ω) + k) / k)) +
            (if arrivalTime Z (lastCycle Z n ω) ω + j = n ∧ Z (lastCycle Z n ω + 1) ω = j ∧
                demandAtHorizon Z Y n ω = k then (1 : ℝ) else 0) /
              (((∑ s ∈ Finset.Icc 1 (lastCycle Z n ω), Y s ω) + k) / k)) := ⟨_, fun _ _ _ => rfl⟩
        have hreal : ∀ ω, (∀ t, 1 ≤ t → Z t ω ∈ Finset.Icc 1 D.J ∧
            ∃ k ∈ Finset.Icc 1 D.K, Y t ω = (k : ℝ)) →
            cpugs h b S Z Y n ω = (∑ j ∈ Finset.Icc 1 D.J, ∑ k ∈ Finset.Icc 1 D.K,
              F j k ω * (sbsCycleCost h b S k j / k)) + truncatedHolding h S Z Y n ω ∧
            (∀ j k, 0 ≤ F j k ω) ∧ 0 ≤ truncatedHolding h S Z Y n ω := by
          intro ω hω
          have hAge : ∀ t, t ≤ arrivalTime Z t ω := by
            intro t
            induction t with
            | zero => simp
            | succ t ih =>
              have e : arrivalTime Z (t+1) ω = arrivalTime Z t ω + Z (t+1) ω :=
                Finset.sum_Icc_succ_top (by omega) _
              have := (Finset.mem_Icc.mp (hω (t+1) (by omega)).1).1
              omega
          have hτ0 : arrivalTime Z (lastCycle Z n ω) ω ≤ n - 1 :=
            Nat.findGreatest_spec (P := fun t => arrivalTime Z t ω ≤ n - 1) (Nat.zero_le n)
              (by simp [arrivalTime])
          have hτn : lastCycle Z n ω < n := by
            have h1 : lastCycle Z n ω ≤ arrivalTime Z (lastCycle Z n ω) ω := hAge _
            omega
          have hτ1 : n ≤ arrivalTime Z (lastCycle Z n ω + 1) ω := by
            have : ¬ (arrivalTime Z (lastCycle Z n ω + 1) ω ≤ n - 1) :=
              Nat.findGreatest_is_greatest (P := fun t => arrivalTime Z t ω ≤ n - 1)
              (Nat.lt_succ_self (lastCycle Z n ω)) (Nat.succ_le_of_lt hτn)
            omega
          have hsplit : arrivalTime Z (lastCycle Z n ω + 1) ω =
              arrivalTime Z (lastCycle Z n ω) ω + Z (lastCycle Z n ω + 1) ω :=
            Finset.sum_Icc_succ_top (by omega) _
          have hYpos : ∀ t, 1 ≤ t → 1 ≤ Y t ω := by
            intro t ht
            obtain ⟨k, hk, e⟩ := (hω t ht).2
            rw [e]; exact_mod_cast (Finset.mem_Icc.mp hk).1
          have hSnn : ∀ τ, 0 ≤ ∑ t ∈ Finset.Icc 1 τ, Y t ω := fun τ =>
            Finset.sum_nonneg (fun t ht => by linarith [hYpos t (Finset.mem_Icc.mp ht).1])
          have hEnn : ∀ τ t, 0 ≤ ∑ s ∈ (Finset.Icc 1 τ).erase t, Y s ω := fun τ t =>
            Finset.sum_nonneg (fun s hs => by
              linarith [hYpos s (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hs)).1])
          have hsumA : ∀ τ, ∀ m : ℝ, 0 ≤ m → ∑ j ∈ Finset.Icc 1 D.J, ∑ k ∈ Finset.Icc 1 D.K,
              (∑ t ∈ Finset.Icc 1 τ, (if Z t ω = j ∧ Y t ω = k then (1 : ℝ) else 0) /
                (((∑ s ∈ (Finset.Icc 1 τ).erase t, Y s ω) + m + k) / k)) * (sbsCycleCost h b S k j / k)
              = ∑ t ∈ Finset.Icc 1 τ, sbsCycleCost h b S (Y t ω) (Z t ω) /
                  ((∑ t ∈ Finset.Icc 1 τ, Y t ω) + m) := by
            intro τ m hm
            simp only [Finset.sum_mul]
            conv_lhs => enter [2, j]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have ht1 := (Finset.mem_Icc.mp ht).1
            obtain ⟨hzt, kt, hkt, hYt⟩ := hω t ht1
            rw [Finset.sum_eq_single (Z t ω)]
            · rw [Finset.sum_eq_single kt]
              · rw [if_pos ⟨rfl, hYt⟩]
                have hE : ∑ s ∈ (Finset.Icc 1 τ).erase t, Y s ω + Y t ω = ∑ t ∈ Finset.Icc 1 τ, Y t ω :=
                  Finset.sum_erase_add _ _ ht
                rw [hYt] at hE ⊢
                have hk0 : (0:ℝ) < kt := by exact_mod_cast (Finset.mem_Icc.mp hkt).1
                rw [show ∑ s ∈ (Finset.Icc 1 τ).erase t, Y s ω + m + (kt:ℝ) =
                  ∑ t ∈ Finset.Icc 1 τ, Y t ω + m by linarith]
                have : 0 < ∑ t ∈ Finset.Icc 1 τ, Y t ω + m := by linarith [hEnn τ t]
                field_simp
              · intro k _ hk
                rw [if_neg]; · simp
                rintro ⟨_, h2⟩
                rw [hYt] at h2
                exact hk (by exact_mod_cast h2.symm)
              · intro h2; exact absurd hkt h2
            · intro j _ hj
              apply Finset.sum_eq_zero
              intro k _
              rw [if_neg]; · simp
              rintro ⟨h2, _⟩
              exact hj h2.symm
            · intro h2; exact absurd hzt h2
          have hFnn : ∀ τ, ∀ (m : ℝ), 0 ≤ m → ∀ (x : ℝ) (j k : ℕ), 0 ≤
              ∑ t ∈ Finset.Icc 1 τ, (if Z t ω = j ∧ Y t ω = k then (1 : ℝ) else 0) /
                (((∑ s ∈ (Finset.Icc 1 τ).erase t, Y s ω) + m + k) / k) +
              (if arrivalTime Z τ ω + j = n ∧ Z (τ + 1) ω = j ∧ x = k then (1 : ℝ) else 0) /
                (((∑ t ∈ Finset.Icc 1 τ, Y t ω) + k) / k) := by
            intro τ m hm x j k
            have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
            refine add_nonneg (Finset.sum_nonneg (fun t _ => ?_)) ?_
            · refine div_nonneg (by split_ifs <;> norm_num) (div_nonneg ?_ hk)
              linarith [hEnn τ t]
            · exact div_nonneg (by split_ifs <;> norm_num) (div_nonneg (by linarith [hSnn τ]) hk)
          obtain ⟨hz1, k1, hk1, hY1⟩ := hω (lastCycle Z n ω + 1) (by omega)
          have hk10 : (1:ℝ) ≤ k1 := by exact_mod_cast (Finset.mem_Icc.mp hk1).1
          simp only [hF]
          by_cases hc : arrivesAtHorizon Z n ω
          · have hXv : demandAtHorizon Z Y n ω = Y (lastCycle Z n ω + 1) ω := if_pos hc
            have htail : tailCost h b S Z Y n ω = sbsCycleCost h b S (Y (lastCycle Z n ω + 1) ω)
                (Z (lastCycle Z n ω + 1) ω) := if_pos hc
            have htr : truncatedHolding h S Z Y n ω = 0 := if_pos hc
            have hc' : arrivalTime Z (lastCycle Z n ω + 1) ω = n := hc
            unfold cpugs
            rw [htail, htr, hXv]
            clear hXv htail htr hc
            generalize lastCycle Z n ω = τ at *
            rw [max_eq_right (by rw [hY1]; exact hk10)]
            have hm : 0 ≤ Y (τ + 1) ω := by linarith [hY1]
            refine ⟨?_, fun j k => hFnn τ _ hm _ j k, le_refl _⟩
            simp only [add_mul, Finset.sum_add_distrib]
            rw [hsumA τ _ hm, add_zero, add_div, Finset.sum_div]
            congr 1
            rw [Finset.sum_eq_single (s := Finset.Icc 1 D.J) (Z (τ + 1) ω)]
            · rw [Finset.sum_eq_single (s := Finset.Icc 1 D.K) k1]
              · rw [if_pos ⟨by omega, rfl, hY1⟩, hY1]
                have hk0 : (0:ℝ) < k1 := by linarith
                have : 0 < ∑ t ∈ Finset.Icc 1 τ, Y t ω + k1 := by linarith [hSnn τ]
                field_simp
              · intro k _ hk
                rw [if_neg]; · simp
                rintro ⟨_, _, h2⟩
                rw [hY1] at h2
                exact hk (by exact_mod_cast h2.symm)
              · intro h2; exact absurd hk1 h2
            · intro j _ hj
              apply Finset.sum_eq_zero
              intro k _
              rw [if_neg]; · simp
              rintro ⟨_, h2, _⟩
              exact hj h2.symm
            · intro h2; exact absurd hz1 h2
          · have hXv : demandAtHorizon Z Y n ω = 0 := if_neg hc
            have htail : tailCost h b S Z Y n ω =
                h * ∑ l ∈ Finset.Icc 1 (n - arrivalTime Z (lastCycle Z n ω) ω), S l := if_neg hc
            have htr : truncatedHolding h S Z Y n ω =
                (h * ∑ l ∈ Finset.Icc 1 (n - arrivalTime Z (lastCycle Z n ω) ω), S l) /
                ((∑ t ∈ Finset.Icc 1 (lastCycle Z n ω), Y t ω) + 1) := if_neg hc
            have hc' : arrivalTime Z (lastCycle Z n ω + 1) ω ≠ n := hc
            unfold cpugs
            rw [htail, htr, hXv]
            clear hXv htail htr hc
            generalize lastCycle Z n ω = τ at *
            rw [max_eq_left zero_le_one]
            have hlt : n - arrivalTime Z τ ω < Z (τ + 1) ω := by omega
            have hJ := (Finset.mem_Icc.mp hz1).2
            have hSS : 0 ≤ ∑ l ∈ Finset.Icc 1 (n - arrivalTime Z τ ω), S l :=
              Finset.sum_nonneg (fun l hl => hS l (by simp only [Finset.mem_Icc] at hl ⊢; omega))
            refine ⟨?_, fun j k => hFnn τ _ zero_le_one _ j k,
              div_nonneg (mul_nonneg hh hSS) (by linarith [hSnn τ])⟩
            simp only [add_mul, Finset.sum_add_distrib]
            rw [hsumA τ _ zero_le_one, add_div, Finset.sum_div]
            have hB : ∑ j ∈ Finset.Icc 1 D.J, ∑ k ∈ Finset.Icc 1 D.K,
                (if arrivalTime Z τ ω + j = n ∧ Z (τ + 1) ω = j ∧ (0:ℝ) = k then (1 : ℝ) else 0) /
                  (((∑ t ∈ Finset.Icc 1 τ, Y t ω) + k) / k) * (sbsCycleCost h b S k j / k) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              apply Finset.sum_eq_zero; intro k hk
              rw [if_neg]; · simp
              rintro ⟨_, _, h2⟩
              have : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              linarith
            rw [hB, add_zero]
        have hcnn : ∀ j ∈ Finset.Icc 1 D.J, ∀ k : ℕ, 0 ≤ sbsCycleCost h b S k j / k := by
          intro j hj k
          unfold sbsCycleCost
          have : 0 ≤ ∑ l ∈ Finset.Icc 1 (j - 1), S l :=
            Finset.sum_nonneg (fun l hl => hS l (by simp only [Finset.mem_Icc] at hl hj ⊢; omega))
          exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg hh this) (mul_nonneg hh (le_max_right _ _)))
            (mul_nonneg hb (le_max_right _ _))) (Nat.cast_nonneg k)
        have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (cpugs h b S Z Y n ω) =
            (∑ j ∈ Finset.Icc 1 D.J, ∑ k ∈ Finset.Icc 1 D.K,
              ENNReal.ofReal (F j k ω) * ENNReal.ofReal (sbsCycleCost h b S k j / k)) +
            ENNReal.ofReal (truncatedHolding h S Z Y n ω) := by
          filter_upwards [hgood] with ω hω
          obtain ⟨e, hFn, htn⟩ := hreal ω hω
          rw [e, ENNReal.ofReal_add (Finset.sum_nonneg (fun j hj => Finset.sum_nonneg
            (fun k _ => mul_nonneg (hFn j k) (hcnn j hj k)))) htn,
            ENNReal.ofReal_sum_of_nonneg (fun j hj => Finset.sum_nonneg
            (fun k _ => mul_nonneg (hFn j k) (hcnn j hj k)))]
          congr 1
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hFn j k) (hcnn j hj k))]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [ENNReal.ofReal_mul (hFn j k)]
        have hmF : ∀ j k, Measurable (fun ω => ENNReal.ofReal (F j k ω)) := by
          intro j k; simp only [hF]; exact hmeas j k
        rw [lintegral_congr_ae hpt, lintegral_add_left' (Finset.measurable_sum _ (fun j _ =>
          Finset.measurable_sum _ (fun k _ => (hmF j k).mul_const _))).aemeasurable]
        congr 1
        rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun k _ => (hmF j k).mul_const _))]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [lintegral_finsetSum _ (fun k _ => (hmF j k).mul_const _)]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1
        unfold biasedJointWeight
        simp only [hF]
