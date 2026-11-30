-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem41
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:16:36.060739+00:00
-- url     : https://prove2.me/submissions/b5e6dfbd-c230-41e4-87ff-8ea816f12690

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_b4.hex_c7.Def_NegativeDP_Stationary_Model
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)
open NegativeDP.Stationary (switchAt prefixPlan IsSemiMarkov IsMarkov IsRandomSemiMarkov IsRandomMarkov)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 4.1 (p. 876), discounted and positive bounded cases. For any policy `π` and
`p ∈ P(S)` there are a random semi-Markov `π*` and a random Markov `π**`, chosen before the
return function, with `I(π) = I(π*)` and `pI(π) = pI(π**)` for every return function `r`
(every problem of the same case with the same law of motion, and in case D the same `β`).
The negative case is the published `NegativeDP.Stationary.theorem41`. -/
theorem solution :
    (∀ (P : Problem S A) (π : Plan (S := S) (A := A)) (p : Measure S), IsProbabilityMeasure p →
      ∃ π₁ π₂ : Plan (S := S) (A := A), IsRandomSemiMarkov π₁ ∧ IsRandomMarkov π₂ ∧
        ∀ P' : Problem S A, P'.q = P.q → P'.β = P.β →
          (∀ s, I P' π s = I P' π₁ s) ∧ ∫ s, I P' π s ∂p = ∫ s, I P' π₂ s ∂p) ∧
    (∀ (P : Pos.Problem S A) (π : Plan (S := S) (A := A)) (p : Measure S), IsProbabilityMeasure p →
      ∃ π₁ π₂ : Plan (S := S) (A := A), IsRandomSemiMarkov π₁ ∧ IsRandomMarkov π₂ ∧
        ∀ P' : Pos.Problem S A, P'.q = P.q →
          (∀ s, Pos.I P' π s = Pos.I P' π₁ s) ∧ ∫ s, Pos.I P' π s ∂p = ∫ s, Pos.I P' π₂ s ∂p) := by
            have core : ∀ (P : Problem S A) (π : Plan (S := S) (A := A)) (p : Measure S), IsProbabilityMeasure p →
                ∃ π₁ π₂ : Plan (S := S) (A := A), IsRandomSemiMarkov π₁ ∧ IsRandomMarkov π₂ ∧
                (∀ s n (F : S × A × S → ℝ≥0∞), Measurable F →
                  ∫⁻ x, F (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P π s n =
                  ∫⁻ x, F (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P π₁ s n) ∧
                (∀ n (F : S × A × S → ℝ≥0∞), Measurable F →
                  ∫⁻ s, ∫⁻ x, F (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P π s n ∂p =
                  ∫⁻ s, ∫⁻ x, F (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P π₂ s n ∂p) ∧
                (∀ σ n (F : S × A × S → ℝ≥0∞), Measurable F →
                  Measurable (fun s => ∫⁻ x, F (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P σ s n)) ∧
                (∀ σ s n, IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P σ s n)) := by
              intro P π p hp
              have hq := P.q_markov
              let app : ∀ n, Hist S A n → A → S → Hist S A (n+1) := fun n h a t =>
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A)
                        (Fin.last n)).symm ((h.2, a), h.1), t)
              have happ : ∀ n, Measurable (fun x : (Hist S A n × A) × S => app n x.1.1 x.1.2 x.2) := by
                intro n; simp only [app]; fun_prop
              have hnk : ∀ n, IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
                intro n; unfold DiscountedDP.Stationary.nextKernel; infer_instance
              have L0 : ∀ (σ : Plan (S := S) (A := A)) s n,
                  IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P σ s n) := by
                intro σ s n
                induction n with
                | zero => simp only [DiscountedDP.Stationary.historyLaw]; exact @Measure.dirac.isProbabilityMeasure (Hist S A 0) _ _
                | succ n ih =>
                  have := σ.κ_markov n
                  have := hnk n
                  simp only [DiscountedDP.Stationary.historyLaw]
                  exact Measure.isProbabilityMeasure_map (happ n).aemeasurable
              have L1 : ∀ (σ : Plan (S := S) (A := A)) s n (G : Hist S A (n+1) → ℝ≥0∞), Measurable G →
                  ∫⁻ h, G h ∂DiscountedDP.Stationary.historyLaw P σ s (n+1) =
                    ∫⁻ h, ∫⁻ a, ∫⁻ t, G (app n h a t) ∂P.q (h.2, a) ∂σ.κ n h
                      ∂DiscountedDP.Stationary.historyLaw P σ s n := by
                intro σ s n G hG
                have := σ.κ_markov n
                have := L0 σ s n
                have := hnk n
                simp only [DiscountedDP.Stationary.historyLaw]
                rw [lintegral_map hG (happ n)]
                refine (Measure.lintegral_compProd (hG.comp (happ n))).trans ?_
                refine (Measure.lintegral_compProd ?_).trans ?_
                · exact (hG.comp (happ n)).lintegral_kernel_prod_right'
                · refine lintegral_congr fun h => lintegral_congr fun a => ?_
                  simp only [DiscountedDP.Stationary.nextKernel]
                  rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
                  rfl
              have L2 : ∀ (σ : Plan (S := S) (A := A)) n (G : Hist S A n → ℝ≥0∞), Measurable G →
                  Measurable (fun s => ∫⁻ h, G h ∂DiscountedDP.Stationary.historyLaw P σ s n) := by
                intro σ n
                induction n with
                | zero =>
                  intro G hG
                  simp only [DiscountedDP.Stationary.historyLaw]
                  have : ∀ s, ∫⁻ h, G h ∂(Measure.dirac ((fun i : Fin 0 => Fin.elim0 i), s) : Measure (Hist S A 0)) = G ((fun i : Fin 0 => Fin.elim0 i), s) := fun s => lintegral_dirac' _ hG
                  simp_rw [this]
                  exact hG.comp (measurable_const.prodMk measurable_id)
                | succ n ih =>
                  intro G hG
                  simp_rw [L1 σ _ n G hG]
                  apply ih
                  have := σ.κ_markov n
                  have := hnk n
                  have e : (fun x : Hist S A n × A => ∫⁻ t, G (app n x.1 x.2 t) ∂P.q (x.1.2, x.2)) =
                      fun x => ∫⁻ t, G (app n x.1 x.2 t) ∂DiscountedDP.Stationary.nextKernel P n x := by
                    funext x
                    simp only [DiscountedDP.Stationary.nextKernel]
                    rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
                  have hm2 : Measurable (fun x : Hist S A n × A => ∫⁻ t, G (app n x.1 x.2 t) ∂P.q (x.1.2, x.2)) := by
                    rw [e]; exact (hG.comp (happ n)).lintegral_kernel_prod_right'
                  exact hm2.lintegral_kernel_prod_right'
              -- functionals
              let Ψ : Plan (S := S) (A := A) → S → (n : ℕ) → (S × A → ℝ≥0∞) → ℝ≥0∞ := fun σ s n F =>
                ∫⁻ h, ∫⁻ a, F (h.2, a) ∂σ.κ n h ∂DiscountedDP.Stationary.historyLaw P σ s n
              let χ : Plan (S := S) (A := A) → S → (n : ℕ) → (S → ℝ≥0∞) → ℝ≥0∞ := fun σ s n G =>
                ∫⁻ h, G h.2 ∂DiscountedDP.Stationary.historyLaw P σ s n
              have C1 : ∀ σ s n (G : S → ℝ≥0∞), Measurable G →
                  χ σ s (n+1) G = Ψ σ s n (fun x => ∫⁻ t, G t ∂P.q x) := by
                intro σ s n G hG
                exact L1 σ s n (fun h => G h.2) (hG.comp measurable_snd)
              have C2 : ∀ σ s n (G : S → ℝ≥0∞), Ψ σ s n (fun x => G x.1) = χ σ s n G := by
                intro σ s n G
                have := σ.κ_markov n
                simp only [Ψ, χ, lintegral_const, measure_univ, mul_one]
              have C3 : ∀ σ s (G : S → ℝ≥0∞), Measurable G → χ σ s 0 G = G s := by
                intro σ s G hG
                exact lintegral_dirac' _ (hG.comp measurable_snd)
              have C4 : ∀ σ n (F : S × A → ℝ≥0∞), Measurable F → Measurable (fun s => Ψ σ s n F) := by
                intro σ n F hF
                have := σ.κ_markov n
                exact L2 σ n _ (Measurable.lintegral_kernel_prod_right' (κ := σ.κ n) (f := fun x : Hist S A n × A => F (x.1.2, x.2)) (by fun_prop))
              have C5 : ∀ σ n (G : S → ℝ≥0∞), Measurable G → Measurable (fun s => χ σ s n G) := by
                intro σ n G hG
                exact L2 σ n _ (hG.comp measurable_snd)
              have Iapp : ∀ n (h : Hist S A n) a t, NegativeDP.Stationary.Hist.init (app n h a t) = NegativeDP.Stationary.Hist.init h := by
                intro n h a t
                cases n with
                | zero => rfl
                | succ n =>
                  simp only [app, NegativeDP.Stationary.Hist.init, MeasurableEquiv.piFinSuccAbove_symm_apply]
                  show (Fin.insertNth (α := fun _ : Fin (n+2) => S × A) (Fin.last (n+1)) (h.2, a) h.1 (Fin.castSucc 0)).1 = _
                  rw [Fin.insertNth_last', Fin.snoc_castSucc]
              have Iae : ∀ σ s n, ∀ᵐ h ∂DiscountedDP.Stationary.historyLaw P σ s n, NegativeDP.Stationary.Hist.init h = s := by
                intro σ s n
                have hm : ∀ n, MeasurableSet {h : Hist S A n | NegativeDP.Stationary.Hist.init h ≠ s} := fun n =>
                  ((NegativeDP.Stationary.Hist.measurable_init n) (measurableSet_singleton s)).compl
                rw [ae_iff]
                induction n with
                | zero => 
                  change DiscountedDP.Stationary.historyLaw P σ s 0 {h | NegativeDP.Stationary.Hist.init h ≠ s} = 0
                  simp only [DiscountedDP.Stationary.historyLaw]
                  refine (Measure.dirac_apply' (α := Hist S A 0) _ (hm 0)).trans ?_
                  refine Set.indicator_of_notMem ?_ _
                  intro hh
                  exact hh rfl
                | succ n ih =>
                  have := σ.κ_markov n
                  have := P.q_markov
                  change DiscountedDP.Stationary.historyLaw P σ s (n+1) {h | NegativeDP.Stationary.Hist.init h ≠ s} = 0
                  change DiscountedDP.Stationary.historyLaw P σ s n {h | NegativeDP.Stationary.Hist.init h ≠ s} = 0 at ih
                  rw [← lintegral_indicator_one (hm (n+1)), L1 σ s n _ ((measurable_one.indicator (hm (n+1))))]
                  rw [← lintegral_indicator_one (hm n)] at ih
                  rw [← ih]
                  refine lintegral_congr fun h => ?_
                  have e : ∀ a t, Set.indicator {h : Hist S A (n+1) | NegativeDP.Stationary.Hist.init h ≠ s} (1 : Hist S A (n+1) → ℝ≥0∞) (app n h a t) = Set.indicator {h : Hist S A n | NegativeDP.Stationary.Hist.init h ≠ s} (1 : Hist S A n → ℝ≥0∞) h := by
                    intro a t
                    have hI := Iapp n h a t
                    by_cases hh : NegativeDP.Stationary.Hist.init h = s
                    · rw [Set.indicator_of_notMem (by simpa [hI] using hh), Set.indicator_of_notMem (by simpa using hh)]
                    · rw [Set.indicator_of_mem (by simpa [hI] using hh), Set.indicator_of_mem (by simpa using hh)]
                      rfl
                  simp only [e, lintegral_const, measure_univ, mul_one]
              have Phi : ∀ σ s n (F : S × A × S → ℝ≥0∞), Measurable F →
                  ∫⁻ x, F (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P σ s n =
                    Ψ σ s n (fun y => ∫⁻ t, F (y.1, y.2, t) ∂P.q y) := by
                intro σ s n F hF
                have := σ.κ_markov n
                have := L0 σ s n
                have := hnk n
                simp only [DiscountedDP.Stationary.stageLaw]
                refine (Measure.lintegral_compProd (f := fun x : (Hist S A n × A) × S => F (x.1.1.2, x.1.2, x.2)) (by fun_prop)).trans ?_
                refine (Measure.lintegral_compProd ?_).trans ?_
                · exact (Measurable.lintegral_kernel_prod_right' (κ := DiscountedDP.Stationary.nextKernel P n) (f := fun x : (Hist S A n × A) × S => F (x.1.1.2, x.1.2, x.2)) (by fun_prop))
                · refine lintegral_congr fun h => lintegral_congr fun a => ?_
                  simp only [DiscountedDP.Stationary.nextKernel]
                  rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
              -- semi-Markov construction
              let Km : ℕ → S → Measure (S × A) := fun n s =>
                (DiscountedDP.Stationary.historyLaw P π s n ⊗ₘ π.κ n).map (fun x => (x.1.2, x.2))
              have Km_lint : ∀ n s (F : S × A → ℝ≥0∞), Measurable F → ∫⁻ x, F x ∂Km n s = Ψ π s n F := by
                intro n s F hF
                have := π.κ_markov n
                have := L0 π s n
                simp only [Km]
                rw [lintegral_map hF (by fun_prop)]
                exact Measure.lintegral_compProd (f := fun x : Hist S A n × A => F (x.1.2, x.2)) (by fun_prop)
              have Km_meas : ∀ n, Measurable (Km n) := by
                intro n
                refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
                have e : (fun s => Km n s B) = fun s => Ψ π s n (B.indicator 1) := by
                  funext s
                  rw [← lintegral_indicator_one hB, Km_lint n s _ (measurable_one.indicator hB)]
                rw [e]
                exact C4 π n _ (measurable_one.indicator hB)
              let K : ℕ → Kernel S (S × A) := fun n => ⟨Km n, Km_meas n⟩
              have K_markov : ∀ n, IsMarkovKernel (K n) := by
                intro n
                refine ⟨fun s => ?_⟩
                have := π.κ_markov n
                have := L0 π s n
                exact Measure.isProbabilityMeasure_map (by fun_prop)
              let Kc : ℕ → Kernel (S × S) A := fun n => (K n).condKernel
              have Kc_lint : ∀ n s (F : S × A → ℝ≥0∞), Measurable F →
                  Ψ π s n F = χ π s n (fun x => ∫⁻ a, F (x, a) ∂Kc n (s, x)) := by
                intro n s F hF
                have := K_markov n
                rw [← Km_lint n s F hF]
                change ∫⁻ x, F x ∂K n s = _
                rw [← (K n).disintegrate (K n).condKernel, Kernel.lintegral_compProd _ _ _ hF,
                  Kernel.fst_apply, lintegral_map (hF.lintegral_kernel_prod_right'') measurable_fst]
                change ∫⁻ x, (fun y : S × A => ∫⁻ a, F (y.1, a) ∂Kc n (s, y.1)) x ∂Km n s = _
                rw [Km_lint n s _ (by exact (hF.lintegral_kernel_prod_right'').comp measurable_fst)]
                exact C2 π s n (fun x => ∫⁻ a, F (x, a) ∂Kc n (s, x))
              let π₁ : Plan (S := S) (A := A) := NegativeDP.Stationary.semiMarkovPlan Kc (fun n => inferInstance)
              have π₁semi : IsRandomSemiMarkov π₁ := ⟨Kc, fun n => inferInstance, fun n h => rfl⟩
              have π₁chi : ∀ n s (G : S → ℝ≥0∞), Measurable G → χ π₁ s n G = χ π s n G := by
                intro n s
                induction n with
                | zero => intro G hG; rw [C3 _ _ _ hG, C3 _ _ _ hG]
                | succ n ih =>
                  intro G hG
                  rw [C1 _ _ _ _ hG, C1 _ _ _ _ hG]
                  have hF : Measurable (fun x : S × A => ∫⁻ t, G t ∂P.q x) := Measurable.lintegral_kernel_prod_right' (κ := P.q) (f := fun z : (S × A) × S => G z.2) (hG.comp measurable_snd)
                  generalize (fun x : S × A => ∫⁻ t, G t ∂P.q x) = F at hF ⊢
                  rw [Kc_lint n s F hF, ← ih _ (hF.lintegral_kernel_prod_right'')]
                  refine lintegral_congr_ae ((Iae π₁ s n).mono fun h hh => ?_)
                  change ∫⁻ a, F (h.2, a) ∂Kc n (NegativeDP.Stationary.Hist.init h, h.2) = _
                  rw [hh]
              -- random Markov construction
              let ν : ℕ → Measure (S × A) := fun n => p.bind (K n)
              have ν_lint : ∀ n (F : S × A → ℝ≥0∞), Measurable F → ∫⁻ x, F x ∂ν n = ∫⁻ s, Ψ π s n F ∂p := by
                intro n F hF
                rw [Measure.lintegral_bind (K n).measurable.aemeasurable hF.aemeasurable]
                exact lintegral_congr fun s => Km_lint n s F hF
              have ν_prob : ∀ n, IsProbabilityMeasure (ν n) := by
                intro n
                refine ⟨?_⟩
                have := K_markov n
                rw [← lintegral_one, ν_lint n _ measurable_const]
                have := π.κ_markov n
                simp only [Ψ, lintegral_const, measure_univ, mul_one]
              let Kd : ℕ → Kernel S A := fun n => (ν n).condKernel
              have Kd_lint : ∀ n (F : S × A → ℝ≥0∞), Measurable F →
                  ∫⁻ s, Ψ π s n F ∂p = ∫⁻ s, χ π s n (fun x => ∫⁻ a, F (x, a) ∂Kd n x) ∂p := by
                intro n F hF
                have := ν_prob n
                rw [← ν_lint n F hF]
                rw [← (ν n).disintegrate (ν n).condKernel, Measure.lintegral_compProd hF,
                  Measure.fst, lintegral_map (hF.lintegral_kernel_prod_right') measurable_fst]
                change ∫⁻ x, (fun y : S × A => ∫⁻ a, F (y.1, a) ∂Kd n y.1) x ∂ν n = _
                rw [ν_lint n _ (by exact (hF.lintegral_kernel_prod_right').comp measurable_fst)]
                exact lintegral_congr fun s => C2 π s n (fun x => ∫⁻ a, F (x, a) ∂Kd n x)
              let π₂ : Plan (S := S) (A := A) := NegativeDP.Stationary.randomMarkovPlan Kd (fun n => inferInstance)
              have π₂mk : IsRandomMarkov π₂ := ⟨Kd, fun n => inferInstance, fun n h => rfl⟩
              have π₂chi : ∀ n (G : S → ℝ≥0∞), Measurable G → ∫⁻ s, χ π₂ s n G ∂p = ∫⁻ s, χ π s n G ∂p := by
                intro n
                induction n with
                | zero => intro G hG; exact lintegral_congr fun s => by rw [C3 _ _ _ hG, C3 _ _ _ hG]
                | succ n ih =>
                  intro G hG
                  simp_rw [C1 _ _ _ _ hG]
                  have hF : Measurable (fun x : S × A => ∫⁻ t, G t ∂P.q x) := Measurable.lintegral_kernel_prod_right' (κ := P.q) (f := fun z : (S × A) × S => G z.2) (hG.comp measurable_snd)
                  generalize (fun x : S × A => ∫⁻ t, G t ∂P.q x) = F at hF ⊢
                  rw [Kd_lint n F hF, ← ih _ (hF.lintegral_kernel_prod_right')]
                  rfl
              have π₂psi : ∀ n (F : S × A → ℝ≥0∞), Measurable F → ∫⁻ s, Ψ π₂ s n F ∂p = ∫⁻ s, Ψ π s n F ∂p := by
                intro n F hF
                rw [Kd_lint n F hF, ← π₂chi n _ (hF.lintegral_kernel_prod_right')]
                rfl
              have π₁psi : ∀ n s (F : S × A → ℝ≥0∞), Measurable F → Ψ π₁ s n F = Ψ π s n F := by
                intro n s F hF
                rw [Kc_lint n s F hF, ← π₁chi n s _ (hF.lintegral_kernel_prod_right'')]
                refine lintegral_congr_ae ((Iae π₁ s n).mono fun h hh => ?_)
                change ∫⁻ a, F (h.2, a) ∂Kc n (NegativeDP.Stationary.Hist.init h, h.2) = _
                rw [hh]
              have mF : ∀ F : S × A × S → ℝ≥0∞, Measurable F → Measurable (fun y : S × A => ∫⁻ t, F (y.1, y.2, t) ∂P.q y) :=
                fun F hF => (hF.comp (by fun_prop : Measurable (fun z : (S × A) × S => (z.1.1, z.1.2, z.2)))).lintegral_kernel_prod_right'
              refine ⟨π₁, π₂, π₁semi, π₂mk, ?_, ?_, ?_, ?_⟩
              · intro s n F hF
                rw [Phi π s n F hF, Phi π₁ s n F hF, π₁psi n s _ (mF F hF)]
              · intro n F hF
                simp_rw [Phi _ _ n F hF]
                rw [π₂psi n _ (mF F hF)]
              · intro σ n F hF
                simp_rw [Phi σ _ n F hF]
                exact C4 σ n _ (mF F hF)
              · intro σ s n
                have := σ.κ_markov n
                have := L0 σ s n
                have := hnk n
                simp only [DiscountedDP.Stationary.stageLaw]
                infer_instance
            have hcong : ∀ (P P' : Problem S A), P'.q = P.q → ∀ σ s n,
                DiscountedDP.Stationary.stageLaw P' σ s n = DiscountedDP.Stationary.stageLaw P σ s n := by
              intro P P' hq σ s n
              have hn : ∀ n, DiscountedDP.Stationary.nextKernel P' n = DiscountedDP.Stationary.nextKernel P n := by
                intro n; simp only [DiscountedDP.Stationary.nextKernel, hq]
              have hh : ∀ n, DiscountedDP.Stationary.historyLaw P' σ s n = DiscountedDP.Stationary.historyLaw P σ s n := by
                intro n
                induction n with
                | zero => rfl
                | succ n ih => simp only [DiscountedDP.Stationary.historyLaw, ih, hn n]
              simp only [DiscountedDP.Stationary.stageLaw, hh n, hn n]
            have mOf : ∀ f : S × A × S → ℝ, Measurable f → Measurable (fun y => ENNReal.ofReal (f y)) :=
              fun f hf => ENNReal.measurable_ofReal.comp hf
            refine ⟨?_, ?_⟩
            · intro P π p hp
              obtain ⟨π₁, π₂, h1, h2, hpt, hint, hmeas, hprob⟩ := core P π p hp
              refine ⟨π₁, π₂, h1, h2, fun P' hq hβ => ?_⟩
              obtain ⟨C, hC⟩ := P'.r_bounded
              have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Classical.arbitrary _))
              have mr : Measurable P'.r := P'.r_measurable
              have mnr : Measurable (fun y => -P'.r y) := mr.neg
              have hdec : ∀ σ s n, DiscountedDP.Stationary.stageReward P' σ s n =
                  (∫⁻ x, ENNReal.ofReal (P'.r (x.1.1.2, x.1.2, x.2)) ∂DiscountedDP.Stationary.stageLaw P σ s n).toReal -
                  (∫⁻ x, ENNReal.ofReal (-P'.r (x.1.1.2, x.1.2, x.2)) ∂DiscountedDP.Stationary.stageLaw P σ s n).toReal := by
                intro σ s n
                unfold DiscountedDP.Stationary.stageReward
                rw [hcong P P' hq]
                have := hprob σ s n
                exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
                  (Integrable.of_bound (mr.comp (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun x => hC _))
              have hbd : ∀ σ s n (f : S × A × S → ℝ), (∀ y, f y ≤ C) →
                  (∫⁻ x, ENNReal.ofReal (f (x.1.1.2, x.1.2, x.2)) ∂DiscountedDP.Stationary.stageLaw P σ s n) ≤ ENNReal.ofReal C := by
                intro σ s n f hf
                have := hprob σ s n
                calc _ ≤ ∫⁻ x, ENNReal.ofReal C ∂DiscountedDP.Stationary.stageLaw P σ s n :=
                      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf _)
                  _ = ENNReal.ofReal C := by simp
              have hpos : ∀ y, P'.r y ≤ C := fun y => le_trans (le_abs_self _) (hC y)
              have hneg : ∀ y, -P'.r y ≤ C := fun y => le_trans (neg_le_abs _) (hC y)
              have hsm : ∀ σ n, Measurable (fun s => DiscountedDP.Stationary.stageReward P' σ s n) := by
                intro σ n
                simp_rw [hdec]
                exact ((hmeas σ n _ (mOf _ mr)).ennreal_toReal).sub ((hmeas σ n _ (mOf _ mnr)).ennreal_toReal)
              have hsb : ∀ σ s n, |DiscountedDP.Stationary.stageReward P' σ s n| ≤ C := by
                intro σ s n
                unfold DiscountedDP.Stationary.stageReward
                rw [hcong P P' hq]
                have := hprob σ s n
                have h := norm_integral_le_of_norm_le_const (μ := DiscountedDP.Stationary.stageLaw P σ s n)
                  (f := fun x : (Hist S A n × A) × S => P'.r (x.1.1.2, x.1.2, x.2)) (C := C) (ae_of_all _ fun x => hC _)
                simpa using h
              refine ⟨fun s => ?_, ?_⟩
              · unfold I
                refine tsum_congr fun n => ?_
                rw [hdec, hdec]
                have e1 := hpt s n _ (mOf _ mr)
                have e2 := hpt s n _ (mOf _ mnr)
                try simp only at e1 e2
                rw [e1, e2]
              · have key : ∀ σ, ∫ s, I P' σ s ∂p =
                    ∑' n, P'.β ^ n * ∫ s, DiscountedDP.Stationary.stageReward P' σ s n ∂p := by
                  intro σ
                  unfold I
                  rw [← integral_tsum_of_summable_integral_norm]
                  · refine tsum_congr fun n => ?_
                    rw [integral_const_mul]
                  · intro n
                    refine Integrable.of_bound ((hsm σ n).const_mul _).aestronglyMeasurable (P'.β ^ n * C)
                      (ae_of_all _ fun s => ?_)
                    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg P'.β_nonneg]
                    exact mul_le_mul_of_nonneg_left (hsb σ s n) (pow_nonneg P'.β_nonneg n)
                  · refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun s => norm_nonneg _)
                      (fun n => ?_) ((summable_geometric_of_lt_one P'.β_nonneg P'.β_lt_one).mul_right C)
                    have h := norm_integral_le_of_norm_le_const (μ := p)
                      (f := fun s => ‖P'.β ^ n * DiscountedDP.Stationary.stageReward P' σ s n‖) (C := P'.β ^ n * C)
                      (ae_of_all _ fun s => by
                        rw [norm_norm, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg P'.β_nonneg]
                        exact mul_le_mul_of_nonneg_left (hsb σ s n) (pow_nonneg P'.β_nonneg n))
                    simp only [probReal_univ, mul_one] at h
                    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using h)
                rw [key π, key π₂]
                refine tsum_congr fun n => ?_
                congr 1
                have hI : ∀ σ (f : S × A × S → ℝ), Measurable f → (∀ y, f y ≤ C) → Integrable (fun s =>
                    (∫⁻ x, ENNReal.ofReal (f (x.1.1.2, x.1.2, x.2)) ∂DiscountedDP.Stationary.stageLaw P σ s n).toReal) p := by
                  intro σ f hf hfC
                  refine Integrable.of_bound (hmeas σ n _ (mOf _ hf)).ennreal_toReal.aestronglyMeasurable C (ae_of_all _ fun s => ?_)
                  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
                  exact ENNReal.toReal_le_of_le_ofReal hC0 (hbd σ s n f hfC)
                have hfin : ∀ σ (f : S × A × S → ℝ), (∀ y, f y ≤ C) → ∀ᵐ s ∂p,
                    (∫⁻ x, ENNReal.ofReal (f (x.1.1.2, x.1.2, x.2)) ∂DiscountedDP.Stationary.stageLaw P σ s n) < ⊤ :=
                  fun σ f hfC => ae_of_all _ fun s => lt_of_le_of_lt (hbd σ s n f hfC) ENNReal.ofReal_lt_top
                simp_rw [hdec]
                rw [integral_sub (hI π _ mr hpos) (hI π _ mnr hneg), integral_sub (hI π₂ _ mr hpos) (hI π₂ _ mnr hneg),
                  integral_toReal (hmeas π n _ (mOf _ mr)).aemeasurable (hfin π _ hpos),
                  integral_toReal (hmeas π n _ (mOf _ mnr)).aemeasurable (hfin π _ hneg),
                  integral_toReal (hmeas π₂ n _ (mOf _ mr)).aemeasurable (hfin π₂ _ hpos),
                  integral_toReal (hmeas π₂ n _ (mOf _ mnr)).aemeasurable (hfin π₂ _ hneg)]
                have e1 := hint n _ (mOf _ mr)
                have e2 := hint n _ (mOf _ mnr)
                try simp only at e1 e2
                rw [e1, e2]
            · intro P π p hp
              obtain ⟨π₁, π₂, h1, h2, hpt, hint, hmeas, hprob⟩ := core P.toDisc π p hp
              refine ⟨π₁, π₂, h1, h2, fun P' hq => ?_⟩
              have hq' : P'.toDisc.q = P.toDisc.q := hq
              have hG : ∀ σ s n, Pos.Data.stageGain P'.toData σ s n =
                  ∫⁻ x, ENNReal.ofReal (P'.r (x.1.1.2, x.1.2, x.2)) ∂DiscountedDP.Stationary.stageLaw P.toDisc σ s n := by
                intro σ s n
                unfold Pos.Data.stageGain
                rw [hcong _ _ hq']
              have mr : Measurable P'.r := P'.r_measurable
              refine ⟨fun s => ?_, ?_⟩
              · unfold Pos.I Pos.Data.IE
                congr 1
                refine tsum_congr fun n => ?_
                rw [hG, hG]
                exact hpt s n _ (mOf _ mr)
              · unfold Pos.I
                have hfin : ∀ σ s, P'.IE σ s < ⊤ := by
                  intro σ s
                  obtain ⟨R, _, hR⟩ := P'.return_bounded
                  exact lt_of_le_of_lt (hR σ s) ENNReal.ofReal_lt_top
                have hgm : ∀ σ n, Measurable (fun s => Pos.Data.stageGain P'.toData σ s n) := by
                  intro σ n
                  simp_rw [hG]
                  exact hmeas σ n _ (mOf _ mr)
                have hm : ∀ σ, Measurable (fun s => P'.IE σ s) := fun σ =>
                  Measurable.ennreal_tsum fun n => hgm σ n
                rw [integral_toReal (hm π).aemeasurable (ae_of_all _ (hfin π)),
                  integral_toReal (hm π₂).aemeasurable (ae_of_all _ (hfin π₂))]
                congr 1
                unfold Pos.Data.IE
                rw [lintegral_tsum (fun n => (hgm π n).aemeasurable), lintegral_tsum (fun n => (hgm π₂ n).aemeasurable)]
                refine tsum_congr fun n => ?_
                simp_rw [hG]
                exact hint n _ (mOf _ mr)
