-- Prove2me | solution 1 for SingleMachineSched.AlphaJSched.Supplement.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:45.175856+00:00
-- url     : https://prove2.me/submissions/8fabcfe4-77b8-4a0c-b176-bb69dd905af4

import Mathlib
import Definitions.hex_3a.hex_d7.Def_SingleMachineSched_AlphaJSched_AlphaJSchedule
import Definitions.hex_0a.hex_0a.Def_SingleMachineSched_Shared_RelaxationR

open SingleMachineSched
open SingleMachineSched.AlphaJSched

open MeasureTheory ProbabilityTheory

/-- Theorem 3.4: pairwise independent uniform α_j give expected cost at most 2 Z_R. -/
theorem solution {n : ℕ} (p r : Fin n → ℕ) (w : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hw : ∀ j, 0 < w j)
    (hsort : ∀ j k : Fin n, j ≤ k → w k / p k ≤ w j / p j) :
    ∀ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ →
      (∀ j, μ.map (fun a => a j) = volume.restrict (Set.Ioc 0 1)) →
      (∀ j k, j ≠ k → IndepFun (fun a => a j) (fun a => a k) μ) →
      Integrable (fun a => ∑ j, w j * (alphaCompletion p r a j : ℝ)) μ ∧
        ∫ a, ∑ j, w j * (alphaCompletion p r a j : ℝ) ∂μ ≤
          2 * Shared.zR p r w := by
            classical
            have hrun_some : ∀ τ j, lpRun p r τ = some j → r j ≤ τ ∧ 0 < lpRemaining p r τ j ∧
                ∀ k, r k ≤ τ → 0 < lpRemaining p r τ k → j ≤ k := by
              intro τ j h
              unfold lpRun lpPick at h
              split_ifs at h with hne
              have h' := Option.some.inj h
              have hm := Finset.min'_mem _ hne
              rw [h'] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              refine ⟨hm.1, hm.2, fun k h1 h2 => ?_⟩
              rw [← h']
              exact Finset.min'_le _ _ (by simp [h1, h2])
            have hrun_none : ∀ τ, lpRun p r τ = none → ∀ k, r k ≤ τ → lpRemaining p r τ k = 0 := by
              intro τ h k hk
              unfold lpRun lpPick at h
              split_ifs at h with hne
              by_contra hc
              exact hne ⟨k, by simp [hk]; omega⟩
            have hsucc : ∀ τ j, lpRemaining p r (τ+1) j =
                if lpRun p r τ = some j then lpRemaining p r τ j - 1 else lpRemaining p r τ j := by
              intro τ j; rfl
            have hcnt : ∀ b j, lpRemaining p r b j +
                ∑ τ ∈ Finset.range b, (if lpRun p r τ = some j then 1 else 0) = p j := by
              intro b j
              induction b with
              | zero => simp [lpRemaining]
              | succ b ih =>
                rw [Finset.sum_range_succ, hsucc]
                split_ifs with h
                · have := (hrun_some b j h).2.1
                  omega
                · omega
            have hnotrel : ∀ b j, b ≤ r j → lpRemaining p r b j = p j := by
              intro b j
              induction b with
              | zero => simp [lpRemaining]
              | succ b ih =>
                intro hb
                rw [hsucc, if_neg, ih (by omega)]
                intro h
                have := (hrun_some b j h).1
                omega
            have hmono : ∀ b c j, b ≤ c → lpRemaining p r c j ≤ lpRemaining p r b j := by
              intro b c j hbc
              induction hbc with
              | refl => exact le_rfl
              | step _ ih => 
                refine le_trans ?_ ih
                rw [hsucc]; split_ifs <;> omega
            have hT : ∃ T, ∀ b, T ≤ b → ∀ j, lpRemaining p r b j = 0 := by
              have key : ∀ s, ∑ j, lpRemaining p r ((∑ j, r j) + s) j ≤ (∑ j, p j) - s := by
                intro s
                induction s with
                | zero =>
                  simp only [add_zero, Nat.sub_zero]
                  exact Finset.sum_le_sum fun j _ => by have := hcnt (∑ j, r j) j; omega
                | succ s ih =>
                  rcases hc : lpRun p r ((∑ j, r j) + s) with _ | k
                  · have h0 : ∀ j, lpRemaining p r ((∑ j, r j) + (s+1)) j = 0 := by
                      intro j
                      rw [← add_assoc, hsucc, hc]
                      simp only [reduceCtorEq, if_false]
                      exact hrun_none _ hc j (by
                        have := Finset.single_le_sum (f := r) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
                        omega)
                    simp [h0]
                  · have hk := (hrun_some _ _ hc).2.1
                    have hlt : ∑ j, lpRemaining p r ((∑ j, r j) + (s+1)) j
                        < ∑ j, lpRemaining p r ((∑ j, r j) + s) j := by
                      apply Finset.sum_lt_sum
                      · intro j _; exact hmono _ _ _ (by omega)
                      · refine ⟨k, Finset.mem_univ _, ?_⟩
                        rw [← add_assoc, hsucc, hc, if_pos rfl]
                        omega
                    omega
              refine ⟨(∑ j, r j) + ∑ j, p j, fun b hb j => ?_⟩
              have h1 := key (∑ j, p j)
              have h2 := Finset.single_le_sum (f := fun j => lpRemaining p r ((∑ j, r j) + ∑ j, p j) j) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
              have h3 := hmono _ _ j hb
              omega
            have hblock : ∀ M : Fin n → ℝ, Shared.FeasibleR p r M → ∀ i : Fin n, ∀ b,
                (∀ j ≤ i, r j < b → lpRemaining p r b j = 0) →
                ∑ τ ∈ Finset.range b, (if (∃ j ≤ i, lpRun p r τ = some j) then ((τ:ℝ)+1/2) else 0) ≤
                  ∑ j ∈ Finset.univ.filter (fun j => j ≤ i ∧ r j < b), (p j : ℝ) * M j := by
              intro M hM i
              -- work identity
              have hW : ∀ b, (∀ j ≤ i, r j < b → lpRemaining p r b j = 0) →
                  ∑ j ∈ Finset.univ.filter (fun j => j ≤ i ∧ r j < b), p j =
                    ∑ τ ∈ Finset.range b, (if (∃ j ≤ i, lpRun p r τ = some j) then 1 else 0) := by
                intro b hb
                have h1 : ∀ j ∈ Finset.univ.filter (fun j => j ≤ i ∧ r j < b), p j =
                    ∑ τ ∈ Finset.range b, (if lpRun p r τ = some j then 1 else 0) := by
                  intro j hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  have := hcnt b j
                  rw [hb j hj.1 hj.2] at this
                  omega
                rw [Finset.sum_congr rfl h1, Finset.sum_comm]
                refine Finset.sum_congr rfl fun τ hτ => ?_
                rw [Finset.mem_range] at hτ
                rcases hc : lpRun p r τ with _ | k
                · simp
                · have hk := (hrun_some _ _ hc).1
                  simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
                  have hkb : r k < b := by omega
                  simp [hkb]
              intro b
              induction b using Nat.strong_induction_on with
              | _ b IH =>
              intro hb
              rcases Nat.eq_zero_or_pos b with rfl | hbpos
              · simp
              -- greatest clear a < b
              obtain ⟨a, ⟨hab, hac⟩, hamax⟩ : ∃ a, (a < b ∧ ∀ j ≤ i, r j < a → lpRemaining p r a j = 0) ∧
                  ∀ c, a < c → c < b → ¬ (∀ j ≤ i, r j < c → lpRemaining p r c j = 0) := by
                have hex : ∃ a, a ≤ b - 1 ∧ (∀ j ≤ i, r j < a → lpRemaining p r a j = 0) := ⟨0, by omega, by simp⟩
                have hP := Nat.findGreatest_spec (P := fun a => ∀ j ≤ i, r j < a → lpRemaining p r a j = 0)
                  (n := b - 1) (m := 0) (by omega) (by simp)
                refine ⟨_, ⟨?_, hP⟩, ?_⟩
                · have := Nat.findGreatest_le (P := fun a => ∀ j ≤ i, r j < a → lpRemaining p r a j = 0) (b-1)
                  omega
                · intro c h1 h2
                  exact Nat.findGreatest_is_greatest h1 (by omega)
              have ha := IH a hab hac
              -- idle slot => clear
              have hidle : ∀ τ, (¬ ∃ j ≤ i, lpRun p r τ = some j) → ∀ j ≤ i, r j ≤ τ → lpRemaining p r τ j = 0 := by
                intro τ hτ j hj hrj
                rcases hc : lpRun p r τ with _ | k
                · exact hrun_none _ hc j hrj
                · by_contra hne
                  have := (hrun_some _ _ hc).2.2 j hrj (by omega)
                  exact hτ ⟨k, le_trans this hj, hc⟩
              by_cases hall : ∀ τ, a ≤ τ → τ < b → ∃ j ≤ i, lpRun p r τ = some j
              · -- block
                have hsplit : ∀ f : ℕ → ℝ, ∑ τ ∈ Finset.range b, f τ = ∑ τ ∈ Finset.range a, f τ + ∑ τ ∈ Finset.Ico a b, f τ := by
                  intro f; rw [Finset.sum_range_add_sum_Ico _ hab.le]
                have hdiff : Finset.univ.filter (fun j => j ≤ i ∧ r j < b) =
                    (Finset.univ.filter (fun j => j ≤ i ∧ r j < a)) ∪ (Finset.univ.filter (fun j => j ≤ i ∧ a ≤ r j ∧ r j < b)) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                  constructor
                  · rintro ⟨h1, h2⟩
                    by_cases h3 : r j < a
                    · exact Or.inl ⟨h1, h3⟩
                    · exact Or.inr ⟨h1, by omega, h2⟩
                  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
                    · exact ⟨h1, by omega⟩
                    · exact ⟨h1, h3⟩
                have hdisj : Disjoint (Finset.univ.filter (fun j => j ≤ i ∧ r j < a)) (Finset.univ.filter (fun j => j ≤ i ∧ a ≤ r j ∧ r j < b)) := by
                  rw [Finset.disjoint_left]
                  intro j h1 h2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  omega
                set S := Finset.univ.filter (fun j => j ≤ i ∧ a ≤ r j ∧ r j < b) with hS
                have hpS : ∑ j ∈ S, p j = b - a := by
                  have h1 := hW b hb
                  have h2 := hW a hac
                  rw [hdiff, Finset.sum_union hdisj, h2, ← Finset.sum_range_add_sum_Ico _ hab.le] at h1
                  have h3 : ∑ τ ∈ Finset.Ico a b, (if (∃ j ≤ i, lpRun p r τ = some j) then 1 else 0) = b - a := by
                    rw [Finset.sum_congr rfl (g := fun _ => 1)]
                    · simp
                    · intro τ hτ
                      rw [Finset.mem_Ico] at hτ
                      rw [if_pos (hall τ hτ.1 hτ.2)]
                  rw [h3] at h1
                  omega
                have hSne : S.Nonempty := by
                  by_contra hne
                  rw [Finset.not_nonempty_iff_eq_empty] at hne
                  rw [hne] at hpS
                  simp at hpS
                  omega
                have hpS' : Shared.pSum p S = (b:ℝ) - a := by
                  unfold Shared.pSum
                  rw [← Nat.cast_sub hab.le, ← hpS]; push_cast; rfl
                have hrm : (a:ℝ) ≤ Shared.rmin r S hSne := by
                  unfold Shared.rmin
                  apply Finset.le_inf'
                  intro j hj
                  rw [hS] at hj
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact_mod_cast hj.2.1
                have hcon := hM S hSne
                rw [hpS'] at hcon
                have hba : (a:ℝ) < b := by exact_mod_cast hab
                have hsumI : ∀ c, a ≤ c → ∑ τ ∈ Finset.Ico a c, ((τ:ℝ)+1/2) = ((c:ℝ) - a) * (a + ((c:ℝ)-a)/2) := by
                  intro c hc
                  induction c, hc using Nat.le_induction with
                  | base => simp
                  | succ c hc ih => rw [Finset.sum_Ico_succ_top hc, ih]; push_cast; ring
                rw [hsplit, hdiff, Finset.sum_union hdisj]
                refine add_le_add ha ?_
                rw [Finset.sum_congr rfl (g := fun τ : ℕ => ((τ:ℝ)+1/2))]
                · rw [hsumI b hab.le]
                  refine le_trans ?_ hcon
                  apply mul_le_mul_of_nonneg_left _ (by linarith)
                  linarith
                · intro τ hτ
                  rw [Finset.mem_Ico] at hτ
                  rw [if_pos (hall τ hτ.1 hτ.2)]
              · push Not at hall
                obtain ⟨τ, h1, h2, h3⟩ := hall
                have h3' : ¬ ∃ j ≤ i, lpRun p r τ = some j := by push Not; exact h3
                have h4 := hidle τ h3'
                have hτ : τ + 1 = b := by
                  by_contra hne
                  refine hamax (τ+1) (by omega) (by omega) ?_
                  intro j hj hrj
                  have := h4 j hj (by omega)
                  have := hmono τ (τ+1) j (by omega)
                  omega
                have hτa : τ = a := by
                  by_contra hne
                  exact hamax τ (by omega) (by omega) (fun j hj hrj => h4 j hj hrj.le)
                subst hτa
                subst hτ
                rw [Finset.sum_range_succ, if_neg h3', add_zero]
                refine le_trans ha (le_of_eq ?_)
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine and_congr_right fun hj => ⟨fun h => by omega, fun h => ?_⟩
                by_contra hne
                have e1 := h4 j hj (by omega)
                have e2 := hnotrel τ j (by omega)
                have := hp j
                omega
            have habel : ∀ q y : Fin n → ℝ, (∀ j k : Fin n, j ≤ k → q k ≤ q j) → (∀ j, 0 ≤ q j) →
                (∀ i : Fin n, 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), y j) → 0 ≤ ∑ j, q j * y j := by
              intro q y hq hq0 hy
              set q' : ℕ → ℝ := fun j => if h : j < n then q ⟨j, h⟩ else 0 with hq'
              set y' : ℕ → ℝ := fun j => if h : j < n then y ⟨j, h⟩ else 0 with hy'
              have hY : ∀ m, m < n → 0 ≤ ∑ j ∈ Finset.range (m+1), y' j := by
                intro m hm
                have e := hy ⟨m, hm⟩
                refine le_trans e (le_of_eq ?_)
                rw [Finset.sum_filter]
                have : ∀ j : Fin n, (if j ≤ ⟨m, hm⟩ then y j else 0) = (fun k : ℕ => if k ≤ m then y' k else 0) j := by
                  intro j
                  simp [hy', Fin.le_def]
                rw [Finset.sum_congr rfl (fun j _ => this j), Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ≤ m then y' k else 0) n, ← Finset.sum_filter]
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext k; simp; omega
              have main : ∀ m, m < n → q' m * ∑ j ∈ Finset.range (m+1), y' j ≤ ∑ j ∈ Finset.range (m+1), q' j * y' j := by
                intro m
                induction m with
                | zero => intro h; simp
                | succ m ih =>
                  intro h
                  have i1 := ih (by omega)
                  have i2 := hY m (by omega)
                  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => q' j * y' j)]
                  have i3 : q' (m+1) ≤ q' m := by
                    simp only [hq', h, show m < n by omega, dif_pos]
                    exact hq _ _ (by simp [Fin.le_def])
                  nlinarith [mul_le_mul_of_nonneg_right i3 i2]
              have hfin : ∑ j, q j * y j = ∑ j ∈ Finset.range n, q' j * y' j := by
                rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => q' k * y' k) n]
                exact Finset.sum_congr rfl fun j _ => by simp [hq', hy']
              rw [hfin]
              rcases Nat.eq_zero_or_pos n with h0 | h0
              · rw [h0]; simp
              · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                refine le_trans (mul_nonneg ?_ (hY m (by omega))) (main m (by omega))
                simp only [hq', show m < m + 1 by omega, dif_pos]
                exact hq0 _
            obtain ⟨T, hT⟩ := hT
            have hAeq : ∀ j, lpSet p r j = ⋃ τ ∈ (Finset.range T).filter (fun τ => lpRun p r τ = some j),
                Set.Ico (τ:ℝ) (τ+1) := by
              intro j
              ext x
              simp only [lpSet, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
              constructor
              · rintro ⟨τ, h1, h2⟩
                refine ⟨τ, ⟨?_, h1⟩, h2⟩
                by_contra hc
                have e1 := (hrun_some τ j h1).2.1
                have e2 := hT τ (by omega) j
                omega
              · rintro ⟨τ, ⟨_, h1⟩, h2⟩
                exact ⟨τ, h1, h2⟩
            have hIco : ∀ a b : ℕ, a ≠ b → Disjoint (Set.Ico (a:ℝ) (a+1)) (Set.Ico (b:ℝ) (b+1)) := by
              intro a b hab
              rw [Set.disjoint_left]
              rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
              have e1 : (a:ℝ) < b + 1 := by linarith
              have e2 : (b:ℝ) < a + 1 := by linarith
              have e3 : a < b + 1 := by exact_mod_cast e1
              have e4 : b < a + 1 := by exact_mod_cast e2
              omega
            have hAmeas : ∀ j, MeasurableSet (lpSet p r j) := by
              intro j
              rw [hAeq]
              exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
            have hAvol : ∀ j, volume (lpSet p r j) = (p j : ENNReal) := by
              intro j
              rw [hAeq, measure_biUnion_finset (fun a _ b _ hab => hIco a b hab) (fun _ _ => measurableSet_Ico)]
              simp only [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one]
              have e := hcnt T j
              rw [hT T le_rfl j, zero_add] at e
              rw [← e, Finset.sum_filter]
              push_cast
              rfl
            have hAintble : ∀ j, IntegrableOn (fun t : ℝ => t) (lpSet p r j) := by
              intro j
              rw [hAeq]
              rw [integrableOn_finset_iUnion]
              intro τ _
              exact (continuous_id.integrableOn_Icc (a := (τ:ℝ)) (b := τ+1)).mono_set Set.Ico_subset_Icc_self
            have hAint : ∀ j, ∫ t in lpSet p r j, t =
                ∑ τ ∈ Finset.range T, (if lpRun p r τ = some j then ((τ:ℝ)+1/2) else 0) := by
              intro j
              rw [hAeq, integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) (fun a _ b _ hab => hIco a b hab), Finset.sum_filter]
              · refine Finset.sum_congr rfl fun τ _ => ?_
                split_ifs
                · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_id]
                  ring
                · rfl
              · intro τ _
                exact (continuous_id.integrableOn_Icc (a := (τ:ℝ)) (b := τ+1)).mono_set Set.Ico_subset_Icc_self
            have hAr : ∀ j, ∀ x ∈ lpSet p r j, (r j : ℝ) ≤ x := by
              intro j x hx
              simp only [lpSet, Set.mem_iUnion, exists_prop] at hx
              obtain ⟨τ, h1, h2⟩ := hx
              have e : (r j : ℝ) ≤ τ := by exact_mod_cast (hrun_some τ j h1).1
              exact e.trans h2.1
            have hAT : ∀ j, ∀ x ∈ lpSet p r j, x ≤ T := by
              intro j x hx
              rw [hAeq] at hx
              simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_range] at hx
              obtain ⟨τ, h1, h2⟩ := hx
              have e : ((τ:ℝ) + 1 ) ≤ T := by exact_mod_cast h1.1
              exact h2.2.le.trans e
            have hAdisj : ∀ j k, j ≠ k → Disjoint (lpSet p r j) (lpSet p r k) := by
              intro j k hjk
              rw [Set.disjoint_left]
              intro x hx hy
              simp only [lpSet, Set.mem_iUnion, exists_prop] at hx hy
              obtain ⟨τ, h1, h2⟩ := hx
              obtain ⟨σ, h3, h4⟩ := hy
              by_cases hc : τ = σ
              · subst hc
                rw [h1] at h3
                exact hjk (Option.some.inj h3)
              · exact Set.disjoint_left.mp (hIco τ σ hc) h2 h4
            -- F
            obtain ⟨F, hF⟩ : ∃ F : Fin n → ℝ → ℝ, ∀ j t, F j t = (volume (lpSet p r j ∩ Set.Iic t)).toReal := ⟨_, fun _ _ => rfl⟩
            have hfin : ∀ j (s : Set ℝ), volume (lpSet p r j ∩ s) ≠ ⊤ := by
              intro j s
              refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
              rw [hAvol]; exact ENNReal.natCast_ne_top _
            have hF0 : ∀ j t, 0 ≤ F j t := fun j t => by rw [hF]; exact ENNReal.toReal_nonneg
            have hFvol : ∀ j t, volume (lpSet p r j ∩ Set.Iic t) = ENNReal.ofReal (F j t) := by
              intro j t
              rw [hF, ENNReal.ofReal_toReal (hfin _ _)]
            have hFmono : ∀ j s t, s ≤ t → F j s ≤ F j t := by
              intro j s t hst
              rw [hF, hF]
              exact ENNReal.toReal_mono (hfin _ _) (measure_mono (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr hst)))
            have hFp : ∀ j t, F j t ≤ p j := by
              intro j t
              rw [hF]
              have := ENNReal.toReal_mono (by rw [hAvol]; exact ENNReal.natCast_ne_top _) (measure_mono (μ := volume) (Set.inter_subset_left (s := lpSet p r j) (t := Set.Iic t)))
              rw [hAvol] at this
              simpa using this
            have hFT : ∀ j, F j T = p j := by
              intro j
              rw [hF, Set.inter_eq_left.mpr (show lpSet p r j ⊆ Set.Iic (T:ℝ) from fun x hx => hAT j x hx), hAvol]
              simp
            have hFr : ∀ j (t : ℝ), t < r j → F j t = 0 := by
              intro j t ht
              rw [hF]
              have : lpSet p r j ∩ Set.Iic t = ∅ := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and, not_le]
                intro hx
                exact lt_of_lt_of_le ht (hAr j x hx)
              rw [this]; simp
            have hFcont : ∀ j, Continuous (F j) := by
              intro j
              refine (LipschitzWith.of_le_add (f := F j) fun x y => ?_).continuous
              rw [hF, hF, Real.dist_eq]
              have e1 : volume (lpSet p r j ∩ Set.Iic x) ≤ volume (lpSet p r j ∩ Set.Iic y) + ENNReal.ofReal |x - y| := by
                refine (measure_mono (t := (lpSet p r j ∩ Set.Iic y) ∪ Set.Ioc y x) ?_).trans ((measure_union_le _ _).trans ?_)
                · rintro z ⟨h1, h2⟩
                  by_cases h : z ≤ y
                  · exact Or.inl ⟨h1, h⟩
                  · exact Or.inr ⟨not_le.mp h, h2⟩
                · rw [Real.volume_Ioc]
                  gcongr
                  exact le_abs_self _
              have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _ _, ENNReal.ofReal_ne_top⟩) e1
              rwa [ENNReal.toReal_add (hfin _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (abs_nonneg _)] at e2
            have hFsum : ∀ t, 0 ≤ t → ∑ j, F j t ≤ t := by
              intro t ht
              simp only [hF]
              rw [← ENNReal.toReal_sum (fun j _ => hfin _ _), ← measure_biUnion_finset]
              · have e : volume (⋃ j ∈ (Finset.univ : Finset (Fin n)), lpSet p r j ∩ Set.Iic t) ≤ ENNReal.ofReal t := by
                  refine (measure_mono (t := Set.Icc 0 t) ?_).trans ?_
                  · intro x hx
                    simp only [Set.mem_iUnion, exists_prop] at hx
                    obtain ⟨j, _, h1, h2⟩ := hx
                    exact ⟨le_trans (Nat.cast_nonneg _) (hAr j x h1), h2⟩
                  · rw [Real.volume_Icc, sub_zero]
                exact ENNReal.toReal_le_of_le_ofReal ht e
              · intro a _ b _ hab
                exact (hAdisj a b hab).mono Set.inter_subset_left Set.inter_subset_left
              · intro j _
                exact (hAmeas j).inter measurableSet_Iic
            -- alpha points
            obtain ⟨tt, htt⟩ : ∃ tt : Fin n → ℝ → ℝ, ∀ j x, tt j x = alphaPoint p (lpSet p r) j x := ⟨_, fun _ _ => rfl⟩
            have htt' : ∀ j x, tt j x = sInf {t | x * (p j : ℝ) ≤ F j t} := by
              intro j x
              rw [htt]; unfold alphaPoint
              simp only [hF]
            have hpR : ∀ j, (0:ℝ) < p j := fun j => by exact_mod_cast hp j
            have hEr : ∀ j x, 0 < x → ∀ t, x * (p j : ℝ) ≤ F j t → (r j : ℝ) ≤ t := by
              intro j x hx t ht
              by_contra hc
              rw [hFr j t (not_le.mp hc)] at ht
              have := mul_pos hx (hpR j)
              linarith
            have hG : ∀ j x, 0 < x → x ≤ 1 → ∀ s, tt j x ≤ s ↔ x * (p j : ℝ) ≤ F j s := by
              intro j x hx0 hx1 s
              have hbdd : BddBelow {t | x * (p j : ℝ) ≤ F j t} := ⟨r j, fun t ht => hEr j x hx0 t ht⟩
              have hne : {t | x * (p j : ℝ) ≤ F j t}.Nonempty := ⟨T, by
                simp only [Set.mem_ofPred_eq, hFT]
                nlinarith [hpR j]⟩
              have hcl : IsClosed {t | x * (p j : ℝ) ≤ F j t} := isClosed_le continuous_const (hFcont j)
              have hmem := hcl.csInf_mem hne hbdd
              rw [htt']
              constructor
              · intro h
                exact le_trans hmem (hFmono j _ _ h)
              · intro h
                exact csInf_le hbdd h
            have htr : ∀ j x, 0 < x → x ≤ 1 → (r j : ℝ) ≤ tt j x := by
              intro j x h0 h1
              exact hEr j x h0 _ ((hG j x h0 h1 _).mp le_rfl)
            have htt0 : ∀ j x, 0 ≤ tt j x := by
              intro j x
              by_cases h0 : 0 < x
              · by_cases h1 : x ≤ 1
                · exact le_trans (Nat.cast_nonneg _) (htr j x h0 h1)
                · rw [htt']
                  apply Real.sInf_nonneg
                  intro t ht
                  exact le_trans (Nat.cast_nonneg _) (hEr j x h0 t ht)
              · rw [htt']
                have : {t | x * (p j : ℝ) ≤ F j t} = Set.univ := by
                  ext t
                  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                  have := hF0 j t
                  nlinarith [hpR j]
                rw [this, Real.sInf_univ]
            have htt_out : ∀ j x, x ∉ Set.Ioc (0:ℝ) 1 → tt j x = 0 := by
              intro j x hx
              rw [htt']
              by_cases h0 : 0 < x
              · have h1 : 1 < x := by
                  by_contra h; exact hx ⟨h0, not_lt.mp h⟩
                have : {t | x * (p j : ℝ) ≤ F j t} = ∅ := by
                  ext t
                  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
                  have := hFp j t
                  nlinarith [hpR j]
                rw [this, Real.sInf_empty]
              · have : {t | x * (p j : ℝ) ≤ F j t} = Set.univ := by
                  ext t
                  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                  have := hF0 j t
                  nlinarith [hpR j]
                rw [this, Real.sInf_univ]
            have httm : ∀ j, Measurable (tt j) := by
              intro j
              apply measurable_of_Iic
              intro s
              have : tt j ⁻¹' Set.Iic s = (Set.Ioc 0 1 ∩ {x | x * (p j : ℝ) ≤ F j s}) ∪ ((Set.Ioc 0 1)ᶜ ∩ {x | 0 ≤ s}) := by
                ext x
                simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
                by_cases hx : x ∈ Set.Ioc (0:ℝ) 1
                · simp [hx, hG j x hx.1 hx.2 s]
                · simp [hx, htt_out j x hx]
              rw [this]
              refine (measurableSet_Ioc.inter (measurableSet_le (by fun_prop) measurable_const)).union (measurableSet_Ioc.compl.inter (MeasurableSet.const _))
            have hM : ∀ j, (p j : ℝ) * mLP p r j = ∫ t in lpSet p r j, t := by
              intro j
              unfold mLP meanBusyTime
              have := (hpR j).ne'
              field_simp
            have hM0 : ∀ j, 0 ≤ mLP p r j := by
              intro j
              unfold mLP meanBusyTime
              refine mul_nonneg (by positivity) (setIntegral_nonneg (hAmeas j) fun x hx => le_trans (Nat.cast_nonneg _) (hAr j x hx))
            have hEt : ∀ j, ∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (tt j x) = ENNReal.ofReal (mLP p r j) := by
              intro j
              have e1 := lintegral_eq_lintegral_meas_lt (volume.restrict (Set.Ioc (0:ℝ) 1)) (f := tt j)
                (Filter.Eventually.of_forall fun x => htt0 j x) (httm j).aemeasurable
              have e2 := lintegral_eq_lintegral_meas_lt (volume.restrict (lpSet p r j)) (f := fun t => t)
                ((ae_restrict_iff' (hAmeas j)).mpr (Filter.Eventually.of_forall fun x hx => le_trans (Nat.cast_nonneg _) (hAr j x hx))) measurable_id.aemeasurable
              have e3 : ENNReal.ofReal (p j) * ∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (tt j x) = ∫⁻ t in lpSet p r j, ENNReal.ofReal t := by
                rw [e1, e2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                apply lintegral_congr
                intro s
                rw [Measure.restrict_apply (measurableSet_lt measurable_const (httm j)),
                  Measure.restrict_apply (show MeasurableSet {a : ℝ | s < a} from measurableSet_Ioi)]
                have s1 : {x | s < tt j x} ∩ Set.Ioc 0 1 = if 0 ≤ s then Set.Ioc (F j s / p j) 1 else Set.Ioc (F j s / p j) 1 := by
                  rw [ite_self]
                  ext x
                  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
                  constructor
                  · rintro ⟨h1, h2, h3⟩
                    refine ⟨?_, h3⟩
                    rw [div_lt_iff₀ (hpR j)]
                    by_contra hc
                    exact absurd ((hG j x h2 h3 s).mpr (not_lt.mp hc)) (not_le.mpr h1)
                  · rintro ⟨h1, h3⟩
                    have h2 : 0 < x := lt_of_le_of_lt (div_nonneg (hF0 j s) (hpR j).le) h1
                    refine ⟨?_, h2, h3⟩
                    rw [div_lt_iff₀ (hpR j)] at h1
                    by_contra hc
                    exact absurd ((hG j x h2 h3 s).mp (not_lt.mp hc)) (not_le.mpr h1)
                rw [s1, ite_self, Real.volume_Ioc, ← ENNReal.ofReal_mul (hpR j).le]
                have s2 : volume ({a | s < a} ∩ lpSet p r j) = ENNReal.ofReal (p j) - ENNReal.ofReal (F j s) := by
                  have : {a | s < a} ∩ lpSet p r j = lpSet p r j \ (lpSet p r j ∩ Set.Iic s) := by
                    ext x
                    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Iic, not_and, not_le]
                    tauto
                  rw [this, measure_sdiff Set.inter_subset_left ((hAmeas j).inter measurableSet_Iic).nullMeasurableSet (hfin _ _), hAvol, hFvol]
                  simp
                rw [s2, ← ENNReal.ofReal_sub _ (hF0 j s)]
                congr 1
                have := (hpR j).ne'
                field_simp
              have e4 : ∫⁻ t in lpSet p r j, ENNReal.ofReal t = ENNReal.ofReal (p j) * ENNReal.ofReal (mLP p r j) := by
                rw [← ENNReal.ofReal_mul (hpR j).le, hM, ofReal_integral_eq_lintegral_ofReal (hAintble j)]
                exact (ae_restrict_iff' (hAmeas j)).mpr (Filter.Eventually.of_forall fun x hx => le_trans (Nat.cast_nonneg _) (hAr j x hx))
              rw [e4] at e3
              exact (ENNReal.mul_right_inj (by simpa using (hp j).ne') ENNReal.ofReal_ne_top).mp e3
            -- pointwise bound
            have hC : ∀ a : Fin n → ℝ, (∀ j, a j ∈ Set.Ioc (0:ℝ) 1) → ∀ j,
                (alphaCompletion p r a j : ℝ) ≤ tt j (a j) + p j + ∑ i ∈ Finset.univ.erase j, (if tt i (a i) ≤ tt j (a j) then (p i : ℝ) else 0) := by
              intro a ha j
              have hprec : ∀ k i, precedes p r a k i → tt k (a k) ≤ tt i (a i) := by
                intro k i h
                unfold precedes at h
                rw [← htt, ← htt] at h
                rcases h with h | h
                · exact h.le
                · exact h.1.le
              unfold alphaCompletion listCompletion
              obtain ⟨k, hk, hk2⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter (fun k => precedes p r a k j))
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, le_rfl⟩⟩⟩ (fun k => r k + ∑ i ∈ Finset.univ.filter (fun i => precedes p r a k i ∧ precedes p r a i j), p i)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              have hk3 : ((r k + ∑ i ∈ Finset.univ.filter (fun i => precedes p r a k i ∧ precedes p r a i j), p i : ℕ) : ℝ) ≤ tt j (a j) + p j + ∑ i ∈ Finset.univ.erase j, (if tt i (a i) ≤ tt j (a j) then (p i : ℝ) else 0) := by
                push_cast
                have h1 := htr k (a k) (ha k).1 (ha k).2
                have h2 := hprec k j hk
                have h3 : ∑ i ∈ Finset.univ.filter (fun i => precedes p r a k i ∧ precedes p r a i j), (p i : ℝ) ≤ ∑ i, (if tt i (a i) ≤ tt j (a j) then (p i : ℝ) else 0) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_le_sum fun i _ => ?_
                  by_cases hi : precedes p r a k i ∧ precedes p r a i j
                  · rw [if_pos hi, if_pos (hprec i j hi.2)]
                  · rw [if_neg hi]; split_ifs
                    · positivity
                    · exact le_rfl
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos le_rfl] at h3
                linarith
              convert hk3 using 2
            have hLB : ∀ M : Fin n → ℝ, Shared.FeasibleR p r M → ∑ j, w j * mLP p r j ≤ ∑ j, w j * M j := by
              intro M hMf
              have hrT : ∀ j, r j < T := by
                intro j
                by_contra hc
                have e1 := hnotrel T j (by omega)
                have e2 := hT T le_rfl j
                have := hp j
                omega
              have h1 := habel (fun j => w j / p j) (fun j => (p j : ℝ) * (M j - mLP p r j)) hsort
                (fun j => div_nonneg (hw j).le (hpR j).le) ?_
              · have h2 : ∑ j, w j / p j * ((p j : ℝ) * (M j - mLP p r j)) = ∑ j, w j * M j - ∑ j, w j * mLP p r j := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have := (hpR j).ne'
                  field_simp
                linarith
              · intro i
                have h2 := hblock M hMf i T (fun j _ _ => hT T le_rfl j)
                have h3 : Finset.univ.filter (fun j => j ≤ i ∧ r j < T) = Finset.univ.filter (fun j => j ≤ i) := by
                  ext j; simp [hrT j]
                rw [h3] at h2
                have h4 : ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), (p j : ℝ) * mLP p r j =
                    ∑ τ ∈ Finset.range T, (if (∃ j ≤ i, lpRun p r τ = some j) then ((τ:ℝ)+1/2) else 0) := by
                  simp only [hM, hAint]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun τ hτ => ?_
                  rcases hc : lpRun p r τ with _ | k
                  · simp
                  · simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, exists_eq_right']
                simp only [mul_sub, Finset.sum_sub_distrib]
                linarith
            have hZ : ∑ j, w j * mLP p r j + ∑ j, w j * (p j : ℝ) / 2 ≤ Shared.zR p r w := by
              unfold Shared.zR
              apply le_csInf
              · refine Set.Nonempty.image _ ⟨fun _ => ∑ j, (r j : ℝ) + ∑ j, (p j : ℝ), ?_⟩
                intro S hS
                rw [← Finset.sum_mul]
                change Shared.pSum p S * _ ≤ Shared.pSum p S * _
                have e0 : 0 ≤ Shared.pSum p S := Finset.sum_nonneg fun j _ => (hpR j).le
                apply mul_le_mul_of_nonneg_left _ e0
                have e1 : Shared.pSum p S ≤ ∑ j, (p j : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg fun j => (hpR j).le
                have e2 : Shared.rmin r S hS ≤ ∑ j, (r j : ℝ) := by
                  obtain ⟨j, hj⟩ := hS
                  refine (Finset.inf'_le _ hj).trans ?_
                  exact Finset.single_le_sum (f := fun j => (r j : ℝ)) (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ j)
                linarith
              · rintro _ ⟨M, hMf, rfl⟩
                have := hLB M hMf
                simp only [Shared.objR, mul_add, Finset.sum_add_distrib]
                have e : ∑ j, w j * ((p j : ℝ)/2) = ∑ j, w j * (p j : ℝ) / 2 :=
                  Finset.sum_congr rfl fun j _ => by ring
                rw [e]
                linarith
            intro μ hμ hunif hind
            have hmeasE : ∀ j : Fin n, Measurable (fun a : Fin n → ℝ => a j) := fun j => measurable_pi_apply j
            have hae : ∀ᵐ a ∂μ, ∀ j, a j ∈ Set.Ioc (0:ℝ) 1 := by
              rw [ae_all_iff]
              intro j
              have h1 : ∀ᵐ x ∂(μ.map (fun a => a j)), x ∈ Set.Ioc (0:ℝ) 1 := by
                rw [hunif j]; exact ae_restrict_mem measurableSet_Ioc
              exact ae_of_ae_map (hmeasE j).aemeasurable h1
            have hCmeas : ∀ j, Measurable (fun a : Fin n → ℝ => alphaCompletion p r a j) := by
              intro j
              have h1 : Measurable (fun a : Fin n → ℝ => precedes p r a) := by
                refine measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun i => ?_
                refine measurable_to_prop ?_
                have m1 : Measurable (fun a : Fin n → ℝ => tt k (a k)) := (httm k).comp (hmeasE k)
                have m2 : Measurable (fun a : Fin n → ℝ => tt i (a i)) := (httm i).comp (hmeasE i)
                have : (fun a : Fin n → ℝ => precedes p r a k i) ⁻¹' {True} =
                    {a | tt k (a k) < tt i (a i)} ∪ ({a | tt k (a k) = tt i (a i)} ∩ {a | k ≤ i}) := by
                  ext a
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, eq_iff_iff, iff_true, precedes, ← htt]
                  rfl
                rw [this]
                exact (measurableSet_lt m1 m2).union ((measurableSet_eq_fun m1 m2).inter (MeasurableSet.const _))
              have h2 : Measurable (fun P : Fin n → Fin n → Prop => listCompletion p r P j) := measurable_of_finite _
              exact h2.comp h1
            have hCmeasR : ∀ j, Measurable (fun a : Fin n → ℝ => (alphaCompletion p r a j : ℝ)) := fun j =>
              (measurable_from_top (f := fun k : ℕ => (k:ℝ))).comp (hCmeas j)
            have hCint : ∀ j, Integrable (fun a : Fin n → ℝ => (alphaCompletion p r a j : ℝ)) μ := by
              intro j
              refine Integrable.of_bound (hCmeasR j).aestronglyMeasurable ((∑ i, r i + ∑ i, p i : ℕ) : ℝ) (Filter.Eventually.of_forall fun a => ?_)
              rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
              have : alphaCompletion p r a j ≤ ∑ i, r i + ∑ i, p i := by
                unfold alphaCompletion listCompletion
                apply Finset.sup_le
                intro k _
                apply Nat.add_le_add
                · exact Finset.single_le_sum (f := r) (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
                · exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              exact_mod_cast this
            have hpair : ∀ i j, i ≠ j → ENNReal.ofReal (p i) * μ {a | tt i (a i) ≤ tt j (a j)} ≤
                ∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal (F i (tt j x)) := by
              intro i j hij
              have hB : MeasurableSet {z : ℝ × ℝ | tt i z.2 ≤ tt j z.1} :=
                measurableSet_le ((httm i).comp measurable_snd) ((httm j).comp measurable_fst)
              have e1 : μ {a | tt i (a i) ≤ tt j (a j)} = (μ.map (fun a => (a j, a i))) {z : ℝ × ℝ | tt i z.2 ≤ tt j z.1} := by
                rw [Measure.map_apply ((hmeasE j).prodMk (hmeasE i)) hB]
                rfl
              have e2 := (indepFun_iff_map_prod_eq_prod_map_map (hmeasE j).aemeasurable (hmeasE i).aemeasurable).mp (hind j i hij.symm)
              rw [e1, e2, hunif, hunif, Measure.prod_apply hB, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              apply lintegral_mono
              intro x
              have e3 : (volume.restrict (Set.Ioc (0:ℝ) 1)) (Prod.mk x ⁻¹' {z : ℝ × ℝ | tt i z.2 ≤ tt j z.1}) ≤ ENNReal.ofReal (F i (tt j x) / p i) := by
                rw [Measure.restrict_apply (measurable_prodMk_left hB)]
                refine (measure_mono (t := Set.Ioc 0 (F i (tt j x) / p i)) ?_).trans (by rw [Real.volume_Ioc, sub_zero])
                rintro y ⟨h1, h2, h3⟩
                refine ⟨h2, ?_⟩
                rw [le_div_iff₀ (hpR i)]
                exact (hG i y h2 h3 _).mp h1
              refine (mul_le_mul_right e3 _).trans (le_of_eq ?_)
              rw [← ENNReal.ofReal_mul (hpR i).le]
              congr 1
              have := (hpR i).ne'
              field_simp
            have hEC : ∀ j, ∫ a, (alphaCompletion p r a j : ℝ) ∂μ ≤ 2 * mLP p r j + p j := by
              intro j
              rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun a => Nat.cast_nonneg _) (hCmeasR j).aestronglyMeasurable]
              have hMj := hM0 j
              have hpj := (hpR j).le
              apply ENNReal.toReal_le_of_le_ofReal (by positivity)
              have hBm : ∀ i, MeasurableSet {a : Fin n → ℝ | tt i (a i) ≤ tt j (a j)} := fun i =>
                measurableSet_le ((httm i).comp (hmeasE i)) ((httm j).comp (hmeasE j))
              have s1 : ∫⁻ a, ENNReal.ofReal (alphaCompletion p r a j : ℝ) ∂μ ≤
                  ∫⁻ a, (ENNReal.ofReal (tt j (a j)) + ENNReal.ofReal (p j) + ∑ i ∈ Finset.univ.erase j,
                    ({a : Fin n → ℝ | tt i (a i) ≤ tt j (a j)}.indicator (fun _ => ENNReal.ofReal (p i)) a)) ∂μ := by
                apply lintegral_mono_ae
                filter_upwards [hae] with a ha
                refine (ENNReal.ofReal_le_ofReal (hC a ha j)).trans (le_of_eq ?_)
                rw [ENNReal.ofReal_add (add_nonneg (htt0 _ _) hpj) (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity),
                  ENNReal.ofReal_add (htt0 _ _) hpj, ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs <;> positivity)]
                congr 1
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [Set.indicator_apply, Set.mem_ofPred_eq]
                split_ifs <;> simp
              have mt : Measurable (fun x => ENNReal.ofReal (tt j x)) := (httm j).ennreal_ofReal
              have s2 : ∫⁻ a, (ENNReal.ofReal (tt j (a j)) + ENNReal.ofReal (p j) + ∑ i ∈ Finset.univ.erase j,
                    ({a : Fin n → ℝ | tt i (a i) ≤ tt j (a j)}.indicator (fun _ => ENNReal.ofReal (p i)) a)) ∂μ =
                  ENNReal.ofReal (mLP p r j) + ENNReal.ofReal (p j) +
                    ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (p i) * μ {a | tt i (a i) ≤ tt j (a j)} := by
                have mt1 : Measurable (fun a : Fin n → ℝ => ENNReal.ofReal (tt j (a j))) := mt.comp (hmeasE j)
                have mt2 : Measurable (fun a : Fin n → ℝ => ENNReal.ofReal (tt j (a j)) + ENNReal.ofReal (p j)) := mt1.add measurable_const
                rw [lintegral_add_left mt2, lintegral_add_right _ measurable_const,
                  lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hBm i))]
                congr 1
                · congr 1
                  · rw [← hEt j, ← hunif j, lintegral_map mt (hmeasE j)]
                  · simp
                · refine Finset.sum_congr rfl fun i _ => ?_
                  rw [lintegral_indicator_const (hBm i)]
              have mF : ∀ i, Measurable (fun x => ENNReal.ofReal (F i (tt j x))) := fun i =>
                (((hFcont i).measurable).comp (httm j)).ennreal_ofReal
              have s3 : ∑ i ∈ Finset.univ.erase j, ENNReal.ofReal (p i) * μ {a | tt i (a i) ≤ tt j (a j)} ≤ ENNReal.ofReal (mLP p r j) := by
                refine (Finset.sum_le_sum fun i hi => hpair i j (Finset.ne_of_mem_erase hi)).trans ?_
                rw [← lintegral_finsetSum _ (fun i _ => mF i), ← hEt j]
                apply lintegral_mono
                intro x
                simp only
                rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hF0 _ _)]
                apply ENNReal.ofReal_le_ofReal
                refine le_trans ?_ (hFsum _ (htt0 j x))
                exact Finset.sum_le_univ_sum_of_nonneg fun i => hF0 _ _
              refine s1.trans (s2.le.trans ((add_le_add le_rfl s3).trans (le_of_eq ?_)))
              rw [← ENNReal.ofReal_add hMj hpj, ← ENNReal.ofReal_add (by positivity) hMj]
              congr 1
              ring
            refine ⟨integrable_finsetSum _ fun j _ => (hCint j).const_mul _, ?_⟩
            rw [integral_finsetSum _ fun j _ => (hCint j).const_mul _]
            simp only [integral_const_mul]
            have f1 : ∑ j, w j * ∫ a, (alphaCompletion p r a j : ℝ) ∂μ ≤ ∑ j, w j * (2 * mLP p r j + p j) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hEC j) (hw j).le
            have f2 : ∑ j, w j * (2 * mLP p r j + p j) = 2 * (∑ j, w j * mLP p r j + ∑ j, w j * (p j : ℝ) / 2) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [f2] at f1
            linarith
