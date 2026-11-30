-- Prove2me | solution 1 for OfflinePolicyLearning.Trees.Supplement.theorem3_printed_false
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:13.786414+00:00
-- url     : https://prove2.me/submissions/1ed4adec-c16d-45d4-af65-d689bb750ee8

import Mathlib
import Definitions.hex_86.hex_a1.Def_OfflinePolicyLearning_Regret_Hamming
import Definitions.hex_f6.hex_b9.Def_OfflinePolicyLearning_Regret_Setting

open MeasureTheory Filter Topology
open OfflinePolicyLearning.Regret

open OfflinePolicyLearning

/-- Theorem 3, p. 22, as printed — under Assumptions 1, 2, 3, for the CAIPWL policy of
Algorithm 1 and any `δ > 0` there is `N_δ` such that with probability at least `1 − 2δ`, for all
`n ≥ N_δ`, `R(π̂) ≤ (54.4√2κ(Π) + 435.2 + √(2 log(1/δ)))√(V*/n)` — is false. The negated claim is
the weaker per-`n` form (the bound holds with probability `≥ 1 − 2δ` at each `n ≥ N_δ`, which the
printed common event implies) and adds measurable policies, measurable estimators, a bound on
`|μ̂|` and a positive lower bound on `ê` at each sample size, and evenly sized folds. -/
theorem solution :
    ¬ ∀ (X : Type) [MeasurableSpace X] (d : ℕ) (M : Model X d) (Pol : Set (X → Fin d))
        (K : ℕ) (C : CrossFit X d K),
        Pol.Nonempty → (∀ π ∈ Pol, Measurable π) →
        (∃ η : ℝ, 0 < η ∧ ∀ x a, η ≤ M.e x a) →
        (∃ B : ℝ, ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B) →
        1 < K →
        (∀ (n : ℕ) (k : Fin K),
          n / K ≤ (Finset.univ.filter fun i : Fin n => C.fold n i = k).card ∧
          (Finset.univ.filter fun i : Fin n => C.fold n i = k).card ≤ n / K + 1) →
        (∀ (n : ℕ) (k : Fin K) (a : Fin d),
          Measurable fun q : ({i : Fin n // C.fold n i ≠ k} → Obs X d) × X =>
            C.μhat n k q.1 q.2 a) →
        (∀ (n : ℕ) (k : Fin K) (a : Fin d),
          Measurable fun q : ({i : Fin n // C.fold n i ≠ k} → Obs X d) × X =>
            C.ehat n k q.1 q.2 a) →
        (∀ n : ℕ, ∃ b : ℝ, ∀ k T x a, |C.μhat n k T x a| ≤ b) →
        (∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ k T x a, c ≤ C.ehat n k T x a) →
        (∀ (k : Fin K) (a : Fin d),
          Tendsto (fun n : ℕ => (n : ℝ) * (C.mseMu M n k a * C.mseE M n k a)) atTop (𝓝 0)) →
        (∃ Cc Dc ω : ℝ, 0 < Cc ∧ 0 < Dc ∧ 0 < ω ∧ ω < 1 / 2 ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 →
            hammingCoverNum ε Pol ≠ ⊤ ∧
            ((hammingCoverNum ε Pol).toNat : ℝ) ≤ Cc * Real.exp (Dc * (1 / ε) ^ ω)) →
        ∀ πh : (n : ℕ) → (Fin n → Draw X d) → X → Fin d,
          (∀ n D, πh n D ∈ Pol) →
          (∀ n D, ∀ π ∈ Pol, C.Qhat D π ≤ C.Qhat D (πh n D)) →
          ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
            ENNReal.ofReal (1 - 2 * δ) ≤ M.sample n {D | M.regret Pol (πh n D) ≤
              (54.4 * Real.sqrt 2 * (entropyIntegral Pol).toReal + 435.2 +
                  Real.sqrt (2 * Real.log (1 / δ))) * Real.sqrt (M.Vstar Pol / n)} := by
                    intro H
                    obtain ⟨y0, hy0⟩ : ∃ y : Fin 2 → ℝ, y = ![1, 0] := ⟨_, rfl⟩
                    have hy00 : y0 0 = 1 := by simp [hy0]
                    have hy01 : y0 1 = 0 := by simp [hy0]
                    obtain ⟨νA, hνA⟩ : ∃ ν : Measure (Fin 2),
                        ν = (2⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1) := ⟨_, rfl⟩
                    have hνA_single : ∀ a : Fin 2, νA {a} = 2⁻¹ := by
                      intro a; subst hνA; fin_cases a <;> simp
                    have hνAprob : IsProbabilityMeasure νA := ⟨by
                      subst hνA; simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
                      rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
                    have hνA_rev : νA.map Fin.rev = νA := by
                      subst hνA
                      have hrev : Measurable (Fin.rev : Fin 2 → Fin 2) := measurable_of_finite _
                      rw [Measure.map_smul, Measure.map_add _ _ hrev, Measure.map_dirac' hrev,
                        Measure.map_dirac' hrev]
                      simp [add_comm]
                    obtain ⟨M, hPX, hY, hA⟩ : ∃ M : Model Unit 2, M.PX = Measure.dirac () ∧
                        M.κY = ProbabilityTheory.Kernel.const Unit (Measure.dirac y0) ∧
                        M.κA = ProbabilityTheory.Kernel.const Unit νA :=
                      ⟨⟨Measure.dirac (), ProbabilityTheory.Kernel.const _ _, ProbabilityTheory.Kernel.const _ _⟩,
                        rfl, rfl, rfl⟩
                    have hlaw : M.law = (Measure.dirac ()).prod ((Measure.dirac y0).prod νA) := by
                      rw [Model.law, hPX, hY, hA, ProbabilityTheory.Kernel.prod_const, Measure.compProd_const]
                    have hlawP : IsProbabilityMeasure M.law := by rw [hlaw]; infer_instance
                    have he : ∀ x a, M.e x a = 1 / 2 := by
                      intro x a; simp [Model.e, hA, hνA_single]
                    have hμ : ∀ x a, M.μ x a = y0 a := by
                      intro x a; simp [Model.μ, hY]
                    have hae : ∀ᵐ ω ∂M.law, ω.2.1 = y0 := by
                      rw [hlaw]
                      have h1 : ∀ᵐ z ∂((Measure.dirac y0).prod νA), z.1 = y0 := by
                        have := (Measure.quasiMeasurePreserving_fst (μ := Measure.dirac y0) (ν := νA)).ae
                          (p := fun y => y = y0) (by simp)
                        exact this
                      exact Measure.quasiMeasurePreserving_snd.ae h1
                    have hy0b : ∀ j, 0 ≤ y0 j ∧ y0 j ≤ 1 := by
                      intro j; fin_cases j <;> simp [hy00, hy01]
                    have hQ : ∀ π : Unit → Fin 2, M.Q π = y0 (π ()) := by
                      intro π
                      unfold Model.Q
                      rw [integral_congr_ae (g := fun _ => y0 (π ())) (by
                        filter_upwards [hae] with ω h
                        rw [h])]
                      simp
                    have hsae : ∀ n, ∀ᵐ D ∂M.sample n, ∀ i, (D i).2.1 = y0 := by
                      intro n
                      rw [ae_all_iff]; intro i
                      exact (Measure.tendsto_eval_ae_ae (i := i) (μ := fun _ : Fin n => M.law)).eventually
                        (p := fun ω : Draw Unit 2 => ω.2.1 = y0) hae
                    have hmap1 : M.law.map (fun ω => ω.2.2) = νA := by
                      rw [hlaw]
                      have : (fun ω : Draw Unit 2 => ω.2.2) = Prod.snd ∘ Prod.snd := rfl
                      rw [this, ← Measure.map_map (measurable_snd (α := Fin 2 → ℝ) (β := Fin 2))
                        (measurable_snd (α := Unit))]
                      change ((((Measure.dirac ()).prod ((Measure.dirac y0).prod νA)).snd).snd) = νA
                      rw [Measure.snd_prod, Measure.snd_prod]
                    have hmapA : ∀ n, (M.sample n).map (fun D i => (D i).2.2) = Measure.pi (fun _ : Fin n => νA) := by
                      intro n
                      unfold Model.sample
                      rw [Measure.pi_map_pi (f := fun _ (ω : Draw Unit 2) => ω.2.2) (fun i => by fun_prop)]
                      simp only [hmap1]
                    have hsym : ∀ n, (Measure.pi fun _ : Fin n => νA).map (fun a i => Fin.rev (a i)) =
                        Measure.pi fun _ => νA := by
                      intro n
                      rw [Measure.pi_map_pi (f := fun _ (a : Fin 2) => Fin.rev a) (fun i => by fun_prop)]
                      simp only [hνA_rev]
                    have hΓ : ∀ ω : Draw Unit 2, ω.2.1 = y0 → ∀ j, M.Γ (obs ω) j = y0 j := by
                      intro ω h j
                      simp [Model.Γ, obs, h, hμ]
                    have hV : M.Vstar Set.univ ≤ 1 := by
                      unfold Model.Vstar
                      have : Nonempty (Set.univ : Set (Unit → Fin 2)) := ⟨⟨fun _ => 0, trivial⟩⟩
                      refine ciSup_le fun πa => ciSup_le fun πb => ?_
                      calc _ ≤ ∫ _ : Draw Unit 2, (1 : ℝ) ∂M.law := by
                            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
                              (integrable_const _) ?_
                            filter_upwards [hae] with ω h
                            rw [hΓ ω h, hΓ ω h]
                            have := hy0b (πa.1 ω.1); have := hy0b (πb.1 ω.1)
                            nlinarith
                        _ = 1 := by simp
                    obtain ⟨C, hfold, hCμ, hCe⟩ : ∃ C : CrossFit Unit 2 2,
                        (∀ n i, C.fold n i = if i.val < n / 2 then 0 else 1) ∧
                        (∀ n k T x a, C.μhat n k T x a = if a = 0 then 1 else (n : ℝ)) ∧
                        (∀ n k T x a, C.ehat n k T x a = 1 / 2) :=
                      ⟨⟨fun n i => if i.val < n / 2 then 0 else 1, fun n _ _ _ a => if a = 0 then 1 else (n : ℝ),
                        fun _ _ _ _ _ => 1 / 2⟩, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
                    have hfoldcard : ∀ (n : ℕ) (k : Fin 2),
                        n / 2 ≤ (Finset.univ.filter fun i : Fin n => C.fold n i = k).card ∧
                        (Finset.univ.filter fun i : Fin n => C.fold n i = k).card ≤ n / 2 + 1 := by
                      intro n k
                      have h0 : (Finset.univ.filter fun i : Fin n => C.fold n i = 0) =
                          Finset.univ.filter fun i : Fin n => (i : ℕ) < n / 2 := by
                        apply Finset.filter_congr; intro i _; rw [hfold]; split_ifs with h <;> simp [h]
                      have h1 : (Finset.univ.filter fun i : Fin n => C.fold n i = 1) =
                          Finset.univ.filter fun i : Fin n => ¬ (i : ℕ) < n / 2 := by
                        apply Finset.filter_congr; intro i _; rw [hfold]; split_ifs with h <;> simp [h]
                      have hc0 : (Finset.univ.filter fun i : Fin n => (i : ℕ) < n / 2).card = n / 2 := by
                        rw [Fin.card_filter_val_lt]; omega
                      have hsum := Finset.card_filter_add_card_filter_not
                        (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n => (i : ℕ) < n / 2)
                      rw [Finset.card_univ, Fintype.card_fin] at hsum
                      fin_cases k
                      · simp only [Fin.zero_eta, h0, hc0]; omega
                      · simp only [Fin.mk_one, h1]; omega
                    have hcov : ∀ ε : ℝ, 0 ≤ ε → hammingCoverNum ε (Set.univ : Set (Unit → Fin 2)) ≤ 2 := by
                      intro ε hε
                      unfold hammingCoverNum
                      refine iSup_le fun m => iSup_le fun _ => iSup_le fun x => ?_
                      have hc : ∀ π : Unit → Fin 2, (![fun _ => 0, fun _ => 1] : Fin 2 → Unit → Fin 2) (π ()) = π := by
                        intro π; funext u; cases u; generalize π () = t; fin_cases t <;> rfl
                      have : hammingCoverNumOn ε (Set.univ : Set (Unit → Fin 2)) x ≤ 2 := by
                        apply Nat.sInf_le
                        refine ⟨![fun _ => 0, fun _ => 1], fun _ => trivial, fun π _ => ⟨π (), ?_⟩⟩
                        rw [hc π]
                        simp [OfflinePolicyLearning.Regret.hammingDist, hε]
                      exact_mod_cast this
                    have htwo : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
                    have hπ : ∀ π : Unit → Fin 2, π = (fun _ => 0) ∨ π = (fun _ => 1) := by
                      intro π
                      rcases htwo (π ()) with h | h
                      · left; funext u; cases u; exact h
                      · right; funext u; cases u; exact h
                    obtain ⟨πh, hπh⟩ : ∃ πh : (n : ℕ) → (Fin n → Draw Unit 2) → Unit → Fin 2, ∀ n D,
                        πh n D = if C.Qhat D (fun _ => 0) ≤ C.Qhat D (fun _ => 1) then (fun _ => 1) else
                          (fun _ => 0) := ⟨fun n D => _, fun _ _ => rfl⟩
                    have hmax : ∀ (n : ℕ) (D : Fin n → Draw Unit 2), ∀ π ∈ (Set.univ : Set (Unit → Fin 2)),
                        C.Qhat D π ≤ C.Qhat D (πh n D) := by
                      intro n D π _
                      rw [hπh]
                      rcases hπ π with rfl | rfl <;> split_ifs with h <;> linarith
                    have hmseE : ∀ n k a, C.mseE M n k a = 0 := by
                      intro n k a
                      unfold CrossFit.mseE
                      simp [hCe, he]
                    have key := H Unit 2 M Set.univ 2 C ⟨fun _ => 0, trivial⟩ (fun π _ => measurable_of_finite π)
                      ⟨1 / 2, by norm_num, fun x a => (he x a).ge⟩
                      ⟨1, fun x => by
                        rw [hY, ProbabilityTheory.Kernel.const_apply]
                        simp only [ae_dirac_eq, eventually_pure]
                        intro a; have := hy0b a; rw [abs_le]; constructor <;> linarith⟩
                      (by norm_num) hfoldcard
                      (fun n k a => by simp only [hCμ]; exact measurable_const)
                      (fun n k a => by simp only [hCe]; exact measurable_const)
                      (fun n => ⟨n + 1, fun k T x a => by
                        rw [hCμ]
                        split_ifs
                        · simp
                        · rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith⟩)
                      (fun n => ⟨1 / 2, by norm_num, fun k T x a => (hCe n k T x a).ge⟩)
                      (fun k a => by simp only [hmseE, mul_zero]; exact tendsto_const_nhds)
                      ⟨2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, fun ε hε _ => by
                        have h2 := hcov ε hε.le
                        have hne : hammingCoverNum ε (Set.univ : Set (Unit → Fin 2)) ≠ ⊤ :=
                          ne_top_of_le_ne_top (by simp) h2
                        refine ⟨hne, ?_⟩
                        have h3 : (hammingCoverNum ε (Set.univ : Set (Unit → Fin 2))).toNat ≤ 2 := by
                          have := ENat.toNat_le_toNat h2 (by simp)
                          simpa using this
                        have h4 : (1 : ℝ) ≤ Real.exp (1 * (1 / ε) ^ (1 / 4 : ℝ)) := Real.one_le_exp (by positivity)
                        have h5 : ((hammingCoverNum ε (Set.univ : Set (Unit → Fin 2))).toNat : ℝ) ≤ 2 := by
                          exact_mod_cast h3
                        nlinarith⟩
                      πh (fun _ _ => trivial) hmax (1 / 8) (by norm_num)
                    obtain ⟨N, hN⟩ := key
                    set A := (54.4 * Real.sqrt 2 * (entropyIntegral (Set.univ : Set (Unit → Fin 2))).toReal + 435.2 +
                        Real.sqrt (2 * Real.log (1 / (1 / 8 : ℝ)))) with hAdef
                    have hA0 : 0 ≤ A := by positivity
                    obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = 2 * (N + ⌈A ^ 2⌉₊) + 1 := ⟨_, rfl⟩
                    have hn := hN n (by omega)
                    have hnpos : (0 : ℝ) < n := by rw [hn_def]; positivity
                    have hnA : A ^ 2 < n := by
                      have h1 := Nat.le_ceil (A ^ 2)
                      have h2 : (⌈A ^ 2⌉₊ : ℝ) < n := by rw [hn_def]; push_cast; linarith
                      linarith
                    have hRHS : A * Real.sqrt (M.Vstar Set.univ / n) < 1 := by
                      calc A * Real.sqrt (M.Vstar Set.univ / n) ≤ A * Real.sqrt (1 / n) :=
                            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hV hnpos.le)) hA0
                        _ < 1 := by
                            rw [one_div, Real.sqrt_inv]
                            have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
                            rw [mul_inv_lt_iff₀ hsq, one_mul]
                            exact (Real.lt_sqrt hA0).2 hnA
                    have hbdd : BddAbove (Set.range fun π' : (Set.univ : Set (Unit → Fin 2)) => M.Q π'.1) := by
                      refine ⟨1, ?_⟩
                      rintro _ ⟨p, rfl⟩
                      show M.Q p.1 ≤ 1
                      rw [hQ]; exact (hy0b _).2
                    have hreg1 : 1 ≤ M.regret Set.univ (fun _ => 1) := by
                      unfold Model.regret
                      have := le_ciSup hbdd ⟨fun _ => 0, trivial⟩
                      simp only [hQ, hy00, hy01] at this ⊢
                      linarith
                    obtain ⟨f, hf⟩ : ∃ f : (Fin n → Draw Unit 2) → (Fin n → Fin 2), f = fun D i => (D i).2.2 :=
                      ⟨_, rfl⟩
                    obtain ⟨S, hS⟩ : ∃ S : Set (Fin n → Fin 2),
                        S = {a | (∑ i, if a i = 1 then (-1 : ℝ) else 1) < 1} := ⟨_, rfl⟩
                    have hsub : {D : Fin n → Draw Unit 2 | M.regret Set.univ (πh n D) ≤
                        A * Real.sqrt (M.Vstar Set.univ / n)} ⊆ f ⁻¹' S ∪ {D | ¬ ∀ i, (D i).2.1 = y0} := by
                      intro D hD
                      by_cases hy : ∀ i, (D i).2.1 = y0
                      swap
                      · right; exact hy
                      left
                      have hG0 : ∀ i, C.GammaHat D i 0 = 1 := by
                        intro i
                        unfold CrossFit.GammaHat CrossFit.μhatAt CrossFit.ehatAt
                        simp only [hCμ, hCe, obs, hy i]
                        rcases htwo (D i).2.2 with h | h <;> simp [h, hy00, hy01]
                      have hG1 : ∀ i, C.GammaHat D i 1 = if f D i = 1 then -(n : ℝ) else n := by
                        intro i
                        unfold CrossFit.GammaHat CrossFit.μhatAt CrossFit.ehatAt
                        simp only [hCμ, hCe, obs, hy i, hf]
                        rcases htwo (D i).2.2 with h | h <;> simp [h, hy00, hy01] <;> ring
                      have hQ0 : C.Qhat D (fun _ => 0) = 1 := by
                        unfold CrossFit.Qhat
                        simp only [hG0]
                        simp
                        field_simp
                      have hQ1 : C.Qhat D (fun _ => 1) = ∑ i, if f D i = 1 then (-1 : ℝ) else 1 := by
                        unfold CrossFit.Qhat
                        simp only [hG1]
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun i _ => ?_
                        split_ifs <;> field_simp
                      rw [Set.mem_preimage, hS, Set.mem_setOf_eq, ← hQ1]
                      by_contra hcon
                      push_neg at hcon
                      have hle : C.Qhat D (fun _ => 0) ≤ C.Qhat D (fun _ => 1) := by rw [hQ0]; exact hcon
                      have hp : πh n D = fun _ => 1 := by rw [hπh, if_pos hle]
                      have hD' : M.regret Set.univ (πh n D) ≤ A * Real.sqrt (M.Vstar Set.univ / n) := hD
                      rw [hp] at hD'
                      linarith
                    have hfm : Measurable f := by rw [hf]; fun_prop
                    have hSm : MeasurableSet S := S.toFinite.measurableSet
                    have hbad : M.sample n {D | ¬ ∀ i, (D i).2.1 = y0} = 0 := ae_iff.mp (hsae n)
                    obtain ⟨g, hg⟩ : ∃ g : (Fin n → Fin 2) → (Fin n → Fin 2), g = fun a i => Fin.rev (a i) :=
                      ⟨_, rfl⟩
                    have hgm : Measurable g := by rw [hg]; fun_prop
                    have hcount : ∀ b : Fin n → Fin 2, (∑ i, if b i = 1 then (-1 : ℝ) else 1) =
                        ((Finset.univ.filter fun i => ¬ b i = 1).card : ℝ) -
                          (Finset.univ.filter fun i => b i = 1).card := by
                      intro b
                      rw [Finset.sum_ite]
                      simp
                      ring
                    have hrev1 : ∀ t : Fin 2, Fin.rev t = 1 ↔ ¬ t = 1 := by decide
                    have hdisj : Disjoint S (g ⁻¹' S) := by
                      rw [Set.disjoint_left]
                      intro a ha hb
                      rw [hS, Set.mem_setOf_eq] at ha
                      rw [Set.mem_preimage, hS, Set.mem_setOf_eq, hg] at hb
                      simp only [hrev1] at hb
                      rw [hcount] at ha
                      rw [Finset.sum_ite] at hb
                      simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, not_not] at hb
                      have hsum := Finset.card_filter_add_card_filter_not
                        (s := (Finset.univ : Finset (Fin n))) (fun i : Fin n => a i = 1)
                      rw [Finset.card_univ, Fintype.card_fin] at hsum
                      set c := (Finset.univ.filter fun i => a i = 1).card
                      set c' := (Finset.univ.filter fun i => ¬ a i = 1).card
                      have h1 : (c' : ℤ) - c < 1 := by exact_mod_cast ha
                      have h2 : -(c' : ℤ) + c < 1 := by exact_mod_cast hb
                      omega
                    have hPg : (Measure.pi fun _ : Fin n => νA) (g ⁻¹' S) = (Measure.pi fun _ : Fin n => νA) S := by
                      rw [← Measure.map_apply hgm hSm, hg, hsym]
                    have hPS : (Measure.pi fun _ : Fin n => νA) S + (Measure.pi fun _ : Fin n => νA) S ≤ 1 := by
                      calc _ = (Measure.pi fun _ : Fin n => νA) (S ∪ g ⁻¹' S) := by
                            rw [measure_union hdisj (hgm hSm), hPg]
                        _ ≤ 1 := prob_le_one
                    have hmain : M.sample n {D : Fin n → Draw Unit 2 | M.regret Set.univ (πh n D) ≤
                        A * Real.sqrt (M.Vstar Set.univ / n)} ≤ (Measure.pi fun _ : Fin n => νA) S := by
                      calc _ ≤ M.sample n (f ⁻¹' S ∪ {D | ¬ ∀ i, (D i).2.1 = y0}) := measure_mono hsub
                        _ ≤ M.sample n (f ⁻¹' S) + M.sample n {D | ¬ ∀ i, (D i).2.1 = y0} := measure_union_le _ _
                        _ = (Measure.pi fun _ : Fin n => νA) S := by
                            rw [hbad, add_zero, ← Measure.map_apply hfm hSm, hf, hmapA]
                    have hfin := le_trans hn hmain
                    have h34 : ENNReal.ofReal (1 - 2 * (1 / 8)) = ENNReal.ofReal (3 / 4) := by norm_num
                    rw [h34] at hfin
                    have hcon : ENNReal.ofReal (3 / 4) + ENNReal.ofReal (3 / 4) ≤ 1 :=
                      le_trans (add_le_add hfin hfin) hPS
                    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_le_one] at hcon
                    norm_num at hcon
