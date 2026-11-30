-- Prove2me | solution 1 for StochSQP.Vanishing.Supplement.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:30.517169+00:00
-- url     : https://prove2.me/submissions/00c4d068-e33c-48d9-92d1-fddbdac32326

import Mathlib
import Definitions.hex_9f.hex_c7.Def_StochSQP_Vanishing_Supplement_Stochastic

open StochSQP
open StochSQP.Vanishing
open StochSQP.Vanishing.Supplement

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

theorem solution
    {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Problem n m) (A : Params) (M : Process Ω n m)
    (X : Set (E n)) (κH ζH t pτ : ℝ)
    (hmodel : StochasticModel P A M μ X κH ζH)
    (h6 : Assumption6 P A M μ t pτ)
    (K J : ℕ) (hJ : (sMax A t : ℝ) / pτ + 1 < (J : ℝ)) :
    (cond μ (lowerEvent P A M t)) {ω | J ≤ opportunityCount P A M K ω} ≤
      ENNReal.ofReal (Real.exp (-pτ * ((J : ℝ) - 1) / 2 *
        (1 - (sMax A t : ℝ) / (pτ * ((J : ℝ) - 1))) ^ 2)) := by
          classical
          obtain ⟨hV, -, hC, -, -, hpath⟩ := hmodel
          obtain ⟨ht, hp, hp1, hlow, -, h6c⟩ := h6
          obtain ⟨-, -, hτ0, -, -, -, -, -, -, -, -, hε, hε1, -⟩ := hV
          have hl : ∀ ω k, ENNReal.ofReal t ≤ trueTrial P A (M.path ω) k := by
            intro ω k; have := hlow ω; simp only [lowerEvent, Set.mem_setOf_eq] at this; exact this k
          have hgm : ∀ k, Measurable (fun ω => (M.path ω).g k) := fun k => (hC k).1
          have hτm : ∀ k, Measurable (fun ω => (M.path ω).τ k) := by
            intro k
            obtain ⟨F, hF, hFe⟩ := (hC k).2.2.1
            have : (fun ω => (M.path ω).τ k) = fun ω => (F (fun i : Fin (k+1) => (M.path ω).g i.val)).2.2.2.2.1 := by
              funext ω; rw [← hFe ω]
            rw [this]
            exact (hF.comp (measurable_pi_lambda _ (fun i => hgm i.val))).snd.snd.snd.snd.fst
          have hprevm : ∀ k, Measurable (fun ω => prev (M.path ω).τ A.τ₀ k) := by
            intro k; cases k with
            | zero => exact measurable_const
            | succ k => exact hτm k
          have hPOm : ∀ k, MeasurableSet (previousOpportunity P A M k) :=
            fun k => measurableSet_lt (hC k).2.2.2 (ENNReal.measurable_ofReal.comp (hprevm k))
          have hRDm : ∀ k, MeasurableSet (reduction A M k) := fun k => measurableSet_lt (hτm k) (hprevm k)
          have hWsucc : ∀ k ω, W A M (k+1) ω = W A M k ω + (if ω ∈ reduction A M k then 1 else 0) := by
            intro k ω; simp only [W, Finset.sum_range_succ]
          have hW0 : ∀ ω, W A M 0 ω = 0 := by intro ω; simp [W]
          have hWm : ∀ k, Measurable (W A M k) := by
            intro k; induction k with
            | zero => have : W A M 0 = fun _ => 0 := funext hW0
                      rw [this]; exact measurable_const
            | succ k ih =>
              have : W A M (k+1) = fun ω => W A M k ω + (if ω ∈ reduction A M k then 1 else 0) := funext (hWsucc k)
              rw [this]; exact ih.add (Measurable.ite (hRDm k) measurable_const measurable_const)
          have hQ : ∀ k ω, Q P A M k ω = true ↔ ω ∈ previousOpportunity P A M k := by
            intro k ω; simp [Q]
          have hQf : ∀ k ω, Q P A M k ω = false ↔ ω ∉ previousOpportunity P A M k := by
            intro k ω; simp [Q]
          have hnodem : ∀ k q w, MeasurableSet (node P A M k q w) := by
            intro k q w
            have : node P A M k q w = ⋂ i ∈ Finset.range (k+1), ({ω | Q P A M i ω = q i} ∩ (W A M i) ⁻¹' {w i}) := by
              ext ω; simp [node, Nat.lt_succ_iff]
            rw [this]
            refine Finset.measurableSet_biInter _ (fun i _ => ?_)
            refine MeasurableSet.inter ?_ ((hWm i) (measurableSet_singleton _))
            cases hq : q i
            · have : {ω | Q P A M i ω = false} = (previousOpportunity P A M i)ᶜ := by ext ω; simp [Q]
              rw [this]; exact (hPOm i).compl
            · have : {ω | Q P A M i ω = true} = previousOpportunity P A M i := by ext ω; simp [Q]
              rw [this]; exact hPOm i
          have habs : ∀ a T τk : ℝ, (a ≤ T → τk = a) → (T < a → τk = min ((1 - A.ετ) * a) T) →
              τk ≤ a ∧ (τk < a → τk ≤ (1 - A.ετ) * a) := by
            intro a T τk h1 h2
            rcases le_or_gt a T with h | h
            · rw [h1 h]; exact ⟨le_rfl, fun h' => absurd h' (lt_irrefl _)⟩
            · rw [h2 h]; exact ⟨(min_le_right _ _).trans h.le, fun _ => min_le_left _ _⟩
          have hstep : ∀ ω k, (M.path ω).τ k ≤ prev (M.path ω).τ A.τ₀ k ∧
              (ω ∈ reduction A M k → (M.path ω).τ k ≤ (1 - A.ετ) * prev (M.path ω).τ A.τ₀ k) := by
            intro ω k
            obtain ⟨-, -, -, -, -, -, -, -, hd0, hdne, -⟩ := (hpath ω).1 k
            simp only [reduction, Set.mem_setOf_eq]
            by_cases hd : (M.path ω).d k = 0
            · have := (hd0 hd).1
              exact ⟨this.le, fun hr => by linarith⟩
            · obtain ⟨⟨h1, h2⟩, -⟩ := hdne hd
              by_cases hb : ⟪(M.path ω).g k, (M.path ω).d k⟫_ℝ + ⟪(M.path ω).u k, (M.path ω).H k ((M.path ω).u k)⟫_ℝ ≤ 0
              · have := h1 hb
                exact ⟨this.le, fun hr => by linarith⟩
              · have h2' := h2 (lt_of_not_ge hb)
                simp only at h2'
                exact habs _ _ _ h2'.1 h2'.2
          have hpow : ∀ ω k, prev (M.path ω).τ A.τ₀ k ≤ (1 - A.ετ) ^ (W A M k ω) * A.τ₀ := by
            intro ω k
            induction k with
            | zero => simp [prev, hW0]
            | succ k ih =>
              show (M.path ω).τ k ≤ _
              rw [hWsucc]
              obtain ⟨h1, h2⟩ := hstep ω k
              by_cases hr : ω ∈ reduction A M k
              · rw [if_pos hr, pow_succ]
                calc (M.path ω).τ k ≤ (1 - A.ετ) * prev (M.path ω).τ A.τ₀ k := h2 hr
                  _ ≤ (1 - A.ετ) * ((1 - A.ετ) ^ (W A M k ω) * A.τ₀) := mul_le_mul_of_nonneg_left ih (by linarith)
                  _ = _ := by ring
              · rw [if_neg hr, add_zero]; exact h1.trans ih
          have hlog : Real.log (1 - A.ετ) < 0 := Real.log_neg (by linarith) (by linarith)
          have hopp : ∀ ω k, ω ∈ opportunity P A M k → ω ∈ previousOpportunity P A M k ∧
              ((W A M (k+1) ω : ℤ) < sMax A t) := by
            intro ω k ho
            simp only [opportunity, Set.mem_setOf_eq] at ho
            have hτk := (hstep ω k).1
            refine ⟨?_, ?_⟩
            · simp only [previousOpportunity, Set.mem_setOf_eq]
              exact ho.trans_le (ENNReal.ofReal_le_ofReal hτk)
            · have hlt : t < (M.path ω).τ k := by
                have := (hl ω k).trans_lt ho
                exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1
              have h2 : t < (1 - A.ετ) ^ (W A M (k+1) ω) * A.τ₀ := hlt.trans_le (hpow ω (k+1))
              have h3 : t / A.τ₀ < (1 - A.ετ) ^ (W A M (k+1) ω) := by rw [div_lt_iff₀ hτ0]; exact h2
              have h4 : Real.log (t / A.τ₀) < (W A M (k+1) ω : ℝ) * Real.log (1 - A.ετ) := by
                rw [← Real.log_pow]; exact Real.log_lt_log (div_pos ht hτ0) h3
              have h5 : (W A M (k+1) ω : ℝ) < Real.log (t / A.τ₀) / Real.log (1 - A.ετ) := by
                rw [lt_div_iff_of_neg hlog]; exact h4
              have h6 : (W A M (k+1) ω : ℝ) < ((sMax A t : ℤ) : ℝ) :=
                h5.trans_le (by simp only [sMax]; exact Int.le_ceil _)
              exact_mod_cast h6
          obtain ⟨G, hG0, hG1, hG2⟩ : ∃ G : ℕ → ℕ → ℤ → Set Ω, (∀ j r, G 0 j r = ∅) ∧
              (∀ m r, G (m+1) 0 r = if 0 ≤ r then Set.univ else ∅) ∧
              (∀ m j r, G (m+1) (j+1) r =
                ((previousOpportunity P A M (K-m))ᶜ ∩ G m (j+1) r) ∪
                (previousOpportunity P A M (K-m) ∩ reduction A M (K-m) ∩ G m j (r-1)) ∪
                ((previousOpportunity P A M (K-m) \ reduction A M (K-m)) ∩ G m j r)) := by
            refine ⟨fun m => Nat.rec (motive := fun _ => ℕ → ℤ → Set Ω) (fun _ _ => ∅)
              (fun m Gm j r => Nat.casesOn (motive := fun _ => Set Ω) j (if 0 ≤ r then Set.univ else ∅)
                (fun j => ((previousOpportunity P A M (K-m))ᶜ ∩ Gm (j+1) r) ∪
                  (previousOpportunity P A M (K-m) ∩ reduction A M (K-m) ∩ Gm j (r-1)) ∪
                  ((previousOpportunity P A M (K-m) \ reduction A M (K-m)) ∩ Gm j r))) m, ?_, ?_, ?_⟩
            · intro j r; rfl
            · intro m r; rfl
            · intro m j r; rfl
          have hWmono : ∀ ω a b, a ≤ b → W A M a ω ≤ W A M b ω := by
            intro ω a b hab
            induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b _ ih => rw [hWsucc]; split_ifs <;> omega
          have hpathG : ∀ m k, k + m = K + 1 → ∀ (j : ℕ) (r : ℤ) ω,
              j + 1 ≤ ∑ i ∈ Finset.Ico k (K+1), (if ω ∈ opportunity P A M i then 1 else 0) →
              (∀ i, k ≤ i → i ≤ K → ω ∈ opportunity P A M i → (W A M (i+1) ω : ℤ) - W A M k ω ≤ r) →
              ω ∈ G m j r := by
            intro m
            induction m with
            | zero =>
              intro k hk j r ω hc _
              have : Finset.Ico k (K+1) = ∅ := Finset.Ico_eq_empty (by omega)
              rw [this, Finset.sum_empty] at hc; omega
            | succ m ih =>
              intro k hk j r ω hc hW
              have hkK : K - m = k := by omega
              have hk1 : k < K + 1 := by omega
              cases j with
              | zero =>
                rw [hG1]
                have : ∃ i ∈ Finset.Ico k (K+1), ω ∈ opportunity P A M i := by
                  by_contra hne
                  push_neg at hne
                  have : (∑ i ∈ Finset.Ico k (K+1), (if ω ∈ opportunity P A M i then 1 else 0)) = 0 :=
                    Finset.sum_eq_zero (fun i hi => if_neg (hne i hi))
                  omega
                obtain ⟨i, hi, hoi⟩ := this
                rw [Finset.mem_Ico] at hi
                have h1 := hW i hi.1 (by omega) hoi
                have h2 := hWmono ω k (i+1) (by omega)
                rw [if_pos (by omega)]; trivial
              | succ j =>
                rw [Finset.sum_eq_sum_Ico_succ_bot hk1] at hc
                rw [hG2, hkK]
                simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff]
                by_cases hPO : ω ∈ previousOpportunity P A M k
                · by_cases hR : ω ∈ reduction A M k
                  · have hw : (W A M (k+1) ω : ℤ) = W A M k ω + 1 := by rw [hWsucc, if_pos hR]; push_cast; ring
                    refine Or.inl (Or.inr ⟨⟨hPO, hR⟩, ih (k+1) (by omega) j (r-1) ω ?_ ?_⟩)
                    · split_ifs at hc <;> omega
                    · intro i hi1 hi2 hoi
                      have := hW i (by omega) hi2 hoi
                      omega
                  · have hw : (W A M (k+1) ω : ℤ) = W A M k ω := by rw [hWsucc, if_neg hR]; push_cast; ring
                    refine Or.inr ⟨⟨hPO, hR⟩, ih (k+1) (by omega) j r ω ?_ ?_⟩
                    · split_ifs at hc <;> omega
                    · intro i hi1 hi2 hoi
                      have := hW i (by omega) hi2 hoi
                      omega
                · have hnop : ω ∉ opportunity P A M k := fun h => hPO (hopp ω k h).1
                  refine Or.inl (Or.inl ⟨hPO, ih (k+1) (by omega) (j+1) r ω ?_ ?_⟩)
                  · rw [if_neg hnop] at hc; omega
                  · intro i hi1 hi2 hoi
                    have := hW i (by omega) hi2 hoi
                    have := hWmono ω k (k+1) (by omega)
                    omega
          have hsplit : ∀ (D S T : Set Ω) (b : ENNReal), MeasurableSet T → μ (D ∩ T ∩ S) ≤ b * μ (D ∩ T) →
              μ ((D \ T) ∩ S) ≤ b * μ (D \ T) → μ (D ∩ S) ≤ b * μ D := by
            intro D S T b hT h1 h2
            calc μ (D ∩ S) ≤ μ (D ∩ T ∩ S) + μ ((D \ T) ∩ S) := by
                  refine (measure_mono ?_).trans (measure_union_le _ _)
                  intro ω ⟨hD, hS⟩
                  by_cases h : ω ∈ T
                  · exact Or.inl ⟨⟨hD, h⟩, hS⟩
                  · exact Or.inr ⟨⟨hD, h⟩, hS⟩
              _ ≤ b * μ (D ∩ T) + b * μ (D \ T) := add_le_add h1 h2
              _ = b * μ D := by rw [← mul_add, measure_inter_add_diff _ hT]
          have hchild : ∀ k (q : ℕ → Bool) (w : ℕ → ℕ) b v ω,
              ω ∈ node P A M (k+1) (Function.update q (k+1) b) (Function.update w (k+1) v) ↔
              ω ∈ node P A M k q w ∧ Q P A M (k+1) ω = b ∧ W A M (k+1) ω = v := by
            intro k q w b v ω
            simp only [node, Set.mem_setOf_eq]
            constructor
            · intro h
              refine ⟨fun i hi => ?_, ?_, ?_⟩
              · have := h i (by omega)
                rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at this
              · have := (h (k+1) le_rfl).1; rwa [Function.update_self] at this
              · have := (h (k+1) le_rfl).2; rwa [Function.update_self] at this
            · rintro ⟨h, hb, hv⟩ i hi
              rcases Nat.lt_or_ge i (k+1) with hi' | hi'
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h i (by omega)
              · obtain rfl : i = k+1 := by omega
                rw [Function.update_self, Function.update_self]; exact ⟨hb, hv⟩
          have hnodeW : ∀ k q w ω, ω ∈ node P A M k q w → W A M k ω = w k ∧ Q P A M k ω = q k := by
            intro k q w ω h
            simp only [node, Set.mem_setOf_eq] at h
            exact ⟨(h k le_rfl).2, (h k le_rfl).1⟩
          have hprob : ∀ lam : ℝ, 0 ≤ lam → ∀ mm k, k + mm = K + 1 → ∀ (q : ℕ → Bool) (w : ℕ → ℕ) (j : ℕ) (r : ℤ),
              μ (node P A M k q w ∩ G mm j r) ≤
                ENNReal.ofReal (Real.exp (lam * r) * (1 - pτ * (1 - Real.exp (-lam))) ^ j) * μ (node P A M k q w) := by
            intro lam hlam mm
            have he1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
            have he0 : 0 < Real.exp (-lam) := Real.exp_pos _
            have hθ : 0 ≤ 1 - pτ * (1 - Real.exp (-lam)) := by nlinarith
            induction mm with
            | zero => intro k hk q w j r; rw [hG0, Set.inter_empty, measure_empty]; exact zero_le'
            | succ mm ih =>
              intro k hk q w j r
              have hkK : K - mm = k := by omega
              have e1 : ∀ (b : Bool) (v : ℕ) (R : Set Ω), (∀ ω, ω ∈ node P A M k q w → (W A M (k+1) ω = v ↔ ω ∈ R)) →
                  ∀ ω, ω ∈ node P A M (k+1) (Function.update q (k+1) b) (Function.update w (k+1) v) ↔
                    (ω ∈ node P A M k q w ∩ R) ∧ Q P A M (k+1) ω = b := by
                intro b v R hR ω
                rw [hchild]
                constructor
                · rintro ⟨hC, hb, hv⟩; exact ⟨⟨hC, (hR ω hC).1 hv⟩, hb⟩
                · rintro ⟨⟨hC, hr⟩, hb⟩; exact ⟨hC, hb, (hR ω hC).2 hr⟩
              have hDgen : ∀ (v : ℕ) (R : Set Ω), (∀ ω, ω ∈ node P A M k q w → (W A M (k+1) ω = v ↔ ω ∈ R)) →
                  ∀ j2 r2, μ ((node P A M k q w ∩ R) ∩ G mm j2 r2) ≤
                    ENNReal.ofReal (Real.exp (lam * r2) * (1 - pτ * (1 - Real.exp (-lam))) ^ j2) *
                      μ (node P A M k q w ∩ R) := by
                intro v R hR j2 r2
                apply hsplit _ _ (previousOpportunity P A M (k+1)) _ (hPOm _)
                · have : node P A M k q w ∩ R ∩ previousOpportunity P A M (k+1) =
                      node P A M (k+1) (Function.update q (k+1) true) (Function.update w (k+1) v) := by
                    ext ω; rw [e1 true v R hR ω, Set.mem_inter_iff, hQ]
                  rw [this]; exact ih (k+1) (by omega) _ _ j2 r2
                · have : (node P A M k q w ∩ R) \ previousOpportunity P A M (k+1) =
                      node P A M (k+1) (Function.update q (k+1) false) (Function.update w (k+1) v) := by
                    ext ω; rw [e1 false v R hR ω, Set.mem_diff, hQf]
                  rw [this]; exact ih (k+1) (by omega) _ _ j2 r2
              have hD1 := hDgen (w k + 1) (reduction A M k) (by
                intro ω hC; rw [hWsucc, (hnodeW k q w ω hC).1]
                by_cases hr : ω ∈ reduction A M k
                · simp [hr]
                · simp [hr])
              have hD2 := hDgen (w k) ((reduction A M k)ᶜ) (by
                intro ω hC; rw [hWsucc, (hnodeW k q w ω hC).1]
                by_cases hr : ω ∈ reduction A M k
                · simp [hr]
                · simp [hr])
              have hD2' : ∀ j2 r2, μ ((node P A M k q w \ reduction A M k) ∩ G mm j2 r2) ≤
                    ENNReal.ofReal (Real.exp (lam * r2) * (1 - pτ * (1 - Real.exp (-lam))) ^ j2) *
                      μ (node P A M k q w \ reduction A M k) := by
                intro j2 r2; rw [Set.diff_eq]; exact hD2 j2 r2
              have hCall : ∀ j2 r2, μ (node P A M k q w ∩ G mm j2 r2) ≤
                    ENNReal.ofReal (Real.exp (lam * r2) * (1 - pτ * (1 - Real.exp (-lam))) ^ j2) *
                      μ (node P A M k q w) :=
                fun j2 r2 => hsplit _ _ _ _ (hRDm k) (hD1 j2 r2) (hD2' j2 r2)
              cases j with
              | zero =>
                rw [hG1]
                split_ifs with hr
                · rw [Set.inter_univ]
                  calc μ (node P A M k q w) = 1 * μ (node P A M k q w) := (one_mul _).symm
                    _ ≤ _ := by
                      gcongr
                      rw [pow_zero, mul_one, ← ENNReal.ofReal_one]
                      apply ENNReal.ofReal_le_ofReal
                      apply Real.one_le_exp
                      have : (0:ℝ) ≤ r := by exact_mod_cast hr
                      positivity
                · rw [Set.inter_empty, measure_empty]; exact zero_le'
              | succ j =>
                rw [hG2, hkK]
                by_cases hqk : q k = true
                · have hCPO : ∀ ω, ω ∈ node P A M k q w → ω ∈ previousOpportunity P A M k := by
                    intro ω hC; rw [← hQ, (hnodeW k q w ω hC).2, hqk]
                  have hsub : node P A M k q w ∩ ((previousOpportunity P A M k)ᶜ ∩ G mm (j+1) r ∪
                        previousOpportunity P A M k ∩ reduction A M k ∩ G mm j (r-1) ∪
                        previousOpportunity P A M k \ reduction A M k ∩ G mm j r) ⊆
                      (node P A M k q w ∩ reduction A M k ∩ G mm j (r-1)) ∪
                        ((node P A M k q w \ reduction A M k) ∩ G mm j r) := by
                    rintro ω ⟨hC, (⟨⟨hPO, -⟩ | ⟨⟨hPO, hR⟩, hG⟩⟩ | ⟨⟨hPO, hR⟩, hG⟩)⟩
                    · exact absurd (hCPO ω hC) hPO
                    · exact Or.inl ⟨⟨hC, hR⟩, hG⟩
                    · exact Or.inr ⟨⟨hC, hR⟩, hG⟩
                  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
                  refine (add_le_add (hD1 j (r-1)) (hD2' j r)).trans ?_
                  -- arithmetic
                  have hab := measure_inter_add_diff (μ := μ) (node P A M k q w) (hRDm k)
                  have hpa : ENNReal.ofReal pτ * μ (node P A M k q w) ≤ μ (node P A M k q w ∩ reduction A M k) := by
                    by_cases h0 : μ (node P A M k q w) = 0
                    · rw [h0, mul_zero]; exact zero_le'
                    · have h := h6c k q w
                      simp only at h
                      have hCeq : lowerEvent P A M t ∩ node P A M k q w ∩ previousOpportunity P A M k =
                          node P A M k q w := by
                        ext ω; exact ⟨fun h => h.1.2, fun h => ⟨⟨hlow ω, h⟩, hCPO ω h⟩⟩
                      rw [hCeq, cond_apply (hnodem k q w)] at h
                      have h := h h0
                      calc ENNReal.ofReal pτ * μ (node P A M k q w)
                          ≤ ((μ (node P A M k q w))⁻¹ * μ (node P A M k q w ∩ reduction A M k)) * μ (node P A M k q w) :=
                            by gcongr
                        _ = μ (node P A M k q w ∩ reduction A M k) := by
                            rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
                  set a := μ (node P A M k q w ∩ reduction A M k) with ha_def
                  set b := μ (node P A M k q w \ reduction A M k) with hb_def
                  set c := μ (node P A M k q w) with hc_def
                  have ha_ne : a ≠ ⊤ := measure_ne_top _ _
                  have hb_ne : b ≠ ⊤ := measure_ne_top _ _
                  have hc_ne : c ≠ ⊤ := measure_ne_top _ _
                  have habr : a.toReal + b.toReal = c.toReal := by
                    rw [← ENNReal.toReal_add ha_ne hb_ne, hab]
                  have hpar : pτ * c.toReal ≤ a.toReal := by
                    have := ENNReal.toReal_mono ha_ne hpa
                    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le] at this
                  set e := Real.exp (-lam) with he
                  set θ := 1 - pτ * (1 - e) with hθdef
                  have hB2 : 0 ≤ Real.exp (lam * r) * θ ^ j := by positivity
                  have hB1 : Real.exp (lam * ((r - 1 : ℤ) : ℝ)) * θ ^ j = e * (Real.exp (lam * r) * θ ^ j) := by
                    rw [he, ← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
                  rw [← ENNReal.ofReal_toReal ha_ne, ← ENNReal.ofReal_toReal hb_ne, ← ENNReal.ofReal_toReal hc_ne,
                    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  rw [hB1, pow_succ]
                  have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
                  have h1e : 0 ≤ 1 - e := by linarith
                  have key : (1 - e) * (pτ * c.toReal) ≤ (1 - e) * a.toReal := mul_le_mul_of_nonneg_left hpar h1e
                  have : e * a.toReal + b.toReal ≤ θ * c.toReal := by rw [hθdef]; nlinarith
                  calc e * (Real.exp (lam * r) * θ ^ j) * a.toReal + Real.exp (lam * r) * θ ^ j * b.toReal
                      = (Real.exp (lam * r) * θ ^ j) * (e * a.toReal + b.toReal) := by ring
                    _ ≤ (Real.exp (lam * r) * θ ^ j) * (θ * c.toReal) := mul_le_mul_of_nonneg_left this hB2
                    _ = _ := by ring
                · have hqf : q k = false := by simpa using hqk
                  have hsub : node P A M k q w ∩ ((previousOpportunity P A M k)ᶜ ∩ G mm (j+1) r ∪
                        previousOpportunity P A M k ∩ reduction A M k ∩ G mm j (r-1) ∪
                        previousOpportunity P A M k \ reduction A M k ∩ G mm j r) ⊆
                      node P A M k q w ∩ G mm (j+1) r := by
                    have hCPO : ∀ ω, ω ∈ node P A M k q w → ω ∉ previousOpportunity P A M k := by
                      intro ω hC; rw [← hQf, (hnodeW k q w ω hC).2, hqf]
                    rintro ω ⟨hC, (⟨⟨-, hG⟩ | ⟨⟨hPO, -⟩, -⟩⟩ | ⟨⟨hPO, -⟩, -⟩)⟩
                    · exact ⟨hC, hG⟩
                    · exact absurd hPO (hCPO ω hC)
                    · exact absurd hPO (hCPO ω hC)
                  exact (measure_mono hsub).trans (hCall (j+1) r)
          have hexpq : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x^2/2 := by
            intro x hx
            have ha := Real.sum_le_exp_of_nonneg hx 4
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at ha
            push_cast at ha
            have hb : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (x-1)]
            have h1 : 1 ≤ Real.exp x * (1 - x + x^2/2) := by
              have : (1 + x + x^2/2 + x^3/6) * (1 - x + x^2/2) ≤ Real.exp x * (1 - x + x^2/2) :=
                mul_le_mul_of_nonneg_right (by linarith) hb
              nlinarith [pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]
            calc Real.exp (-x) = Real.exp (-x) * 1 := by ring
              _ ≤ Real.exp (-x) * (Real.exp x * (1 - x + x^2/2)) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
              _ = 1 - x + x^2/2 := by rw [← mul_assoc, ← Real.exp_add]; simp
          have hcond : cond μ (lowerEvent P A M t) = μ := by
            have : lowerEvent P A M t = Set.univ := Set.eq_univ_of_forall hlow
            rw [this, cond_univ]
          rw [hcond]
          rcases Nat.lt_or_ge J 2 with hJ2 | hJ2
          · calc μ {ω | J ≤ opportunityCount P A M K ω} ≤ 1 := prob_le_one
              _ ≤ _ := by
                rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
                apply Real.one_le_exp
                have h1 : (J:ℝ) ≤ 1 := by exact_mod_cast (by omega : J ≤ 1)
                have h2 := sq_nonneg (1 - (sMax A t : ℝ) / (pτ * ((J : ℝ) - 1)))
                have h3 : 0 ≤ -pτ * ((J:ℝ) - 1) / 2 := by nlinarith
                exact mul_nonneg h3 h2
          obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
          have hNR : ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) := by push_cast; ring
          rw [hNR]
          have hN : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          have hμ : 0 < pτ * N := by positivity
          have hsμ : (sMax A t : ℝ) < pτ * N := by
            have : (sMax A t : ℝ) / pτ < N := by push_cast at hJ; linarith
            rwa [div_lt_iff₀ hp, mul_comm] at this
          obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 - (sMax A t : ℝ) / (pτ * N) := ⟨_, rfl⟩
          have hlam0 : 0 ≤ lam := by
            rw [hlam, sub_nonneg, div_le_one hμ]; exact hsμ.le
          have hlamμ : pτ * N * lam = pτ * N - sMax A t := by
            rw [hlam]; field_simp
          -- inclusion
          have hsub : {ω | N + 1 ≤ opportunityCount P A M K ω} ⊆ G (K+1) N (sMax A t - 1) := by
            intro ω hω
            simp only [Set.mem_setOf_eq, opportunityCount] at hω
            refine hpathG (K+1) 0 (by omega) N (sMax A t - 1) ω ?_ ?_
            · rw [← Finset.range_eq_Ico]; exact hω
            · intro i _ _ hoi
              have := (hopp ω i hoi).2
              rw [hW0]; omega
          have hG : μ (G (K+1) N (sMax A t - 1)) ≤
              ENNReal.ofReal (Real.exp (lam * ((sMax A t - 1 : ℤ) : ℝ)) * (1 - pτ * (1 - Real.exp (-lam))) ^ N) := by
            have h := hsplit Set.univ (G (K+1) N (sMax A t - 1)) (previousOpportunity P A M 0) _ (hPOm 0)
              (by
                have : Set.univ ∩ previousOpportunity P A M 0 = node P A M 0 (fun _ => true) (fun _ => 0) := by
                  ext ω; simp [node, hQ, hW0]
                rw [this]; exact hprob lam hlam0 (K+1) 0 (by omega) _ _ N _)
              (by
                have : Set.univ \ previousOpportunity P A M 0 = node P A M 0 (fun _ => false) (fun _ => 0) := by
                  ext ω; simp [node, hQf, hW0]
                rw [this]; exact hprob lam hlam0 (K+1) 0 (by omega) _ _ N _)
            rw [Set.univ_inter, measure_univ, mul_one] at h
            exact h
          refine (measure_mono hsub).trans (hG.trans (ENNReal.ofReal_le_ofReal ?_))
          -- real inequality
          have he := hexpq lam hlam0
          have he1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have hθ0 : 0 ≤ 1 - pτ * (1 - Real.exp (-lam)) := by nlinarith [Real.exp_pos (-lam)]
          have hθ : 1 - pτ * (1 - Real.exp (-lam)) ≤ Real.exp (-(pτ * (1 - Real.exp (-lam)))) := by
            linarith [Real.add_one_le_exp (-(pτ * (1 - Real.exp (-lam))))]
          have hpowle : (1 - pτ * (1 - Real.exp (-lam))) ^ N ≤ Real.exp (N * (-(pτ * (1 - Real.exp (-lam))))) := by
            rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hθ0 hθ N
          have hrhs : -pτ * (N:ℝ) / 2 * (1 - (sMax A t : ℝ) / (pτ * N)) ^ 2 = -(pτ * N) / 2 * lam ^ 2 := by
            rw [hlam]; ring
          rw [hrhs]
          calc Real.exp (lam * ((sMax A t - 1 : ℤ) : ℝ)) * (1 - pτ * (1 - Real.exp (-lam))) ^ N
              ≤ Real.exp (lam * ((sMax A t - 1 : ℤ) : ℝ)) * Real.exp (N * (-(pτ * (1 - Real.exp (-lam))))) :=
                mul_le_mul_of_nonneg_left hpowle (Real.exp_pos _).le
            _ = Real.exp (lam * ((sMax A t - 1 : ℤ) : ℝ) + N * (-(pτ * (1 - Real.exp (-lam))))) := (Real.exp_add _ _).symm
            _ ≤ _ := by
              apply Real.exp_le_exp.2
              push_cast
              have k1 : pτ * N * (lam - lam ^ 2 / 2) ≤ pτ * N * (1 - Real.exp (-lam)) :=
                mul_le_mul_of_nonneg_left (by linarith) hμ.le
              nlinarith
