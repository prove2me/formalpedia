-- Prove2me | solution 1 for RockafellianRelax.Supplement.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:26:43.072128+00:00
-- url     : https://prove2.me/submissions/b4f84696-f3e5-4b1b-934f-24f10042501a

import Mathlib
import Definitions.hex_6c.hex_f2.Def_AubinLipschitz_effDom
import Definitions.hex_1d.hex_84.Def_PerspEpi_SeqEpiConv
import Definitions.hex_a0.hex_3b.Def_RockafellianRelax_IsExact
import Definitions.hex_59.hex_dc.Def_RockafellianRelax_IsStrictlyExact
import Definitions.hex_dd.hex_b5.Def_RockafellianRelax_IsStrictlyLimitExact
import Definitions.hex_3e.hex_c8.Def_RockafellianRelax_Supplement_IsProper
import Definitions.hex_c0.hex_14.Def_RockafellianRelax_Supplement_euclidNorm
import Definitions.hex_a7.hex_a0.Def_RockafellianRelax_Supplement_expObjective
import Definitions.hex_80.hex_24.Def_RockafellianRelax_Supplement_trivialRockafellian
import Definitions.hex_07.hex_3b.Def_RockafellianRelax_Supplement_supportApprox
open Filter Topology

open RockafellianRelax
open RockafellianRelax.Supplement

/-- **Theorem 4.5 (exactness in expectation minimization; support uncertainty), corrected at
`φ ≡ ∞`.** Royset, Chen & Eckstrand, arXiv:2204.04762v4, Theorem 4.5, p.17: "Suppose that f₀ : ℝⁿ → R̄ and g : ℝᵐ × ℝⁿ → R̄ are proper lsc
functions and p, pν ∈ ∆. For the actual problem (4.8), the Rockafellian f in (4.9) is strictly
exact, supported by any ȳ ∈ ℝ^{s+sm}. If θν, λν → ∞, θν‖pν − p‖₂² → 0, and λν‖ξν − ξ‖₂² → 0,
where ξ = (ξ₁, …, ξ_s) ∈ ℝ^{sm}, then the functions {fν, ν ∈ ℕ} in (4.10) are strictly limit-exact
Rockafellians with f as their limit."

Conjuncts: (1) `f` is exact, supported by every `ȳ`; (2) if `dom φ ≠ ∅`, it is strictly exact,
supported by every `ȳ`; (3) under the sequence hypotheses, `fν` epi-converge to `f` and, if
`dom φ ≠ ∅`, are strictly limit-exact, supported by every `ȳ`. The premise `dom φ ≠ ∅` is the
correction: for `φ ≡ ∞` the strict inequality of Definition 3.1 is `∞ > ∞`.

**Formalization Note.** `(u, v) ∈ ℝ^{s+sm}` is one vector `Fin (s + s * m) → ℝ`, and (4.9) is
`trivialRockafellian φ`. (1) and (2) use no sequence hypothesis. `g` is lsc jointly; its sections
need not be proper, continuous or finite. `‖ξν − ξ‖₂²` sums over all `sm` coordinates. -/
theorem solution {m n s : ℕ} (f0 : (Fin n → ℝ) → EReal)
    (g : (Fin m → ℝ) × (Fin n → ℝ) → EReal) (p : Fin s → ℝ) (hp : p ∈ stdSimplex ℝ (Fin s))
    (hf0 : IsProper f0) (hf0lsc : LowerSemicontinuous f0)
    (hg : IsProper g) (hglsc : LowerSemicontinuous g) (ξ : Fin s → Fin m → ℝ) :
    let φ : (Fin n → ℝ) → EReal := expObjective f0 (fun i x => g (ξ i, x)) p
    let f : (Fin (s + s * m) → ℝ) × (Fin n → ℝ) → EReal := trivialRockafellian φ
    (∀ ybar : Fin (s + s * m) → ℝ, IsExact f φ ybar) ∧
      ((AubinLipschitz.effDom φ).Nonempty →
        ∀ ybar : Fin (s + s * m) → ℝ, IsStrictlyExact f φ ybar) ∧
      ∀ (pseq : ℕ → Fin s → ℝ) (ξseq : ℕ → Fin s → Fin m → ℝ) (θ lam : ℕ → ℝ),
        (∀ ν, pseq ν ∈ stdSimplex ℝ (Fin s)) → (∀ ν, 0 ≤ θ ν) → (∀ ν, 0 ≤ lam ν) →
        Tendsto θ atTop atTop → Tendsto lam atTop atTop →
        Tendsto (fun ν => θ ν * euclidNorm (pseq ν - p) ^ 2) atTop (𝓝 0) →
        Tendsto (fun ν => lam ν * ∑ i, ∑ j, (ξseq ν i j - ξ i j) ^ 2) atTop (𝓝 0) →
        let F : ℕ → (Fin (s + s * m) → ℝ) × (Fin n → ℝ) → EReal :=
          fun ν => supportApprox f0 g (pseq ν) (ξseq ν) (θ ν) (lam ν)
        PerspEpi.SeqEpiConv F f ∧
          ((AubinLipschitz.effDom φ).Nonempty →
            ∀ ybar : Fin (s + s * m) → ℝ, IsStrictlyLimitExact F φ ybar) := by
              intro φ f
              have hE : ∀ {ι : Type} [Fintype ι] (x : ι → ℝ), euclidNorm x ^ 2 = ∑ i, x i ^ 2 := by
                intro ι _ x
                unfold euclidNorm
                rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
                simp
              have hrock : RockafellianRelax.IsRockafellian f φ := fun x => by
                simp [f, trivialRockafellian]
              have hmv : ∀ u : Fin (s + s * m) → ℝ, u ≠ 0 → RockafellianRelax.minValue f u = ⊤ := by
                intro u hu
                simp [RockafellianRelax.minValue, f, trivialRockafellian, hu]
              have hpart2 : (AubinLipschitz.effDom φ).Nonempty →
                  ∀ ybar : Fin (s + s * m) → ℝ, RockafellianRelax.IsStrictlyExact f φ ybar := by
                rintro ⟨x0, hx0⟩ ybar
                refine ⟨hrock, fun u hu => ?_⟩
                rw [hmv u hu]
                have h1 : RockafellianRelax.minValue f 0 ≠ ⊤ := by
                  intro h
                  apply hx0
                  have : RockafellianRelax.minValue f 0 ≤ φ x0 := by
                    unfold RockafellianRelax.minValue
                    exact (iInf_le _ x0).trans (by simp [f, trivialRockafellian])
                  rw [h] at this
                  exact top_le_iff.1 this
                exact EReal.add_lt_top h1 (EReal.coe_ne_top _)
              refine ⟨?_, hpart2, ?_⟩
              · intro ybar
                refine ⟨hrock, fun u => ?_⟩
                by_cases hu : u = 0
                · subst hu
                  simp
                · rw [hmv u hu]
                  exact le_top
              intro pseq ξseq θ lam hpseq hθ0 hlam0 hθ hlam hpθ hξlam F
              have hsq : ∀ (a : ℕ → ℝ) (c : ℝ), Tendsto (fun k => (a k - c) ^ 2) atTop (𝓝 0) →
                  Tendsto a atTop (𝓝 c) := by
                intro a c h
                rw [Metric.tendsto_atTop] at h ⊢
                intro ε hε
                obtain ⟨N, hN⟩ := h (ε ^ 2) (by positivity)
                refine ⟨N, fun k hk => ?_⟩
                have := hN k hk
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at this
                rw [Real.dist_eq]
                exact abs_lt_of_sq_lt_sq this hε.le
              have hdiv : ∀ (t : ℕ → ℝ) (S : ℕ → ℝ), Tendsto t atTop atTop → (∀ k, 0 ≤ S k) →
                  Tendsto (fun k => t k * S k) atTop (𝓝 0) → Tendsto S atTop (𝓝 0) := by
                intro t S ht hS h
                have h1 : ∀ᶠ k in atTop, 1 ≤ t k := ht.eventually_ge_atTop 1
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
                  (Eventually.of_forall hS) ?_
                filter_upwards [h1] with k hk
                nlinarith [hS k]
              have hpconv : ∀ i, Tendsto (fun k => pseq k i) atTop (𝓝 (p i)) := by
                have e : ∀ k, euclidNorm (pseq k - p) ^ 2 = ∑ i, (pseq k i - p i) ^ 2 := fun k => by
                  rw [hE]; rfl
                simp_rw [e] at hpθ
                have hS := hdiv θ (fun k => ∑ i, (pseq k i - p i) ^ 2) hθ
                  (fun k => Finset.sum_nonneg fun i _ => sq_nonneg _) hpθ
                intro i
                apply hsq
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
                  (fun k => sq_nonneg _) (fun k => ?_)
                exact Finset.single_le_sum (f := fun i => (pseq k i - p i) ^ 2) (fun i _ => sq_nonneg _)
                  (Finset.mem_univ i)
              have hξconv : ∀ i j, Tendsto (fun k => ξseq k i j) atTop (𝓝 (ξ i j)) := by
                have hS := hdiv lam (fun k => ∑ i, ∑ j, (ξseq k i j - ξ i j) ^ 2) hlam
                  (fun k => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) hξlam
                intro i j
                apply hsq
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
                  (fun k => sq_nonneg _) (fun k => ?_)
                calc (ξseq k i j - ξ i j) ^ 2 ≤ ∑ j, (ξseq k i j - ξ i j) ^ 2 :=
                      Finset.single_le_sum (f := fun j => (ξseq k i j - ξ i j) ^ 2)
                        (fun j _ => sq_nonneg _) (Finset.mem_univ j)
                  _ ≤ ∑ i, ∑ j, (ξseq k i j - ξ i j) ^ 2 :=
                      Finset.single_le_sum (f := fun i => ∑ j, (ξseq k i j - ξ i j) ^ 2)
                        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
              have hξconv' : ∀ i, Tendsto (fun k => ξseq k i) atTop (𝓝 (ξ i)) := fun i =>
                tendsto_pi_nhds.2 (hξconv i)
              have hmin : ∀ (a : ℕ → EReal) (A H : EReal), H ≤ A → (∀ b < A, ∀ᶠ k in atTop, b < a k) →
                  Tendsto (fun k => min (a k) H) atTop (𝓝 H) := by
                intro a A H hHA ha
                rw [tendsto_order]
                refine ⟨fun b hb => ?_, fun b hb =>
                  Eventually.of_forall fun k => lt_of_le_of_lt (min_le_right _ _) hb⟩
                filter_upwards [ha b (lt_of_lt_of_le hb hHA)] with k hk
                exact lt_min hk hb
              have hsum : ∀ (S : Finset (Fin s)) (a : Fin s → ℕ → EReal) (A : Fin s → EReal),
                  (∀ i, A i ≠ ⊥) → (∀ i, Tendsto (a i) atTop (𝓝 (A i))) →
                  Tendsto (fun k => ∑ i ∈ S, a i k) atTop (𝓝 (∑ i ∈ S, A i)) ∧ ∑ i ∈ S, A i ≠ ⊥ := by
                intro S a A hA ha
                induction S using Finset.induction_on with
                | empty => simp
                | insert j S hj ih =>
                  simp only [Finset.sum_insert hj]
                  refine ⟨?_, EReal.add_ne_bot_iff.2 ⟨hA j, ih.2⟩⟩
                  exact (EReal.continuousAt_add (Or.inr ih.2) (Or.inl (hA j))).tendsto.comp
                    ((ha j).prodMk_nhds ih.1)
              have hepi : PerspEpi.SeqEpiConv F f := by
                rintro ⟨w, x⟩
                constructor
                · intro zs hzs
                  have hw : Tendsto (fun k => (zs k).1) atTop (𝓝 w) := (continuous_fst.tendsto _).comp hzs
                  have hx : Tendsto (fun k => (zs k).2) atTop (𝓝 x) := (continuous_snd.tendsto _).comp hzs
                  set u : Fin s → ℝ := (splitPerturbation w).1 with hu_def
                  set v : Fin s → Fin m → ℝ := (splitPerturbation w).2 with hv_def
                  set uk : ℕ → Fin s → ℝ := fun k => (splitPerturbation (zs k).1).1 with huk_def
                  set vk : ℕ → Fin s → Fin m → ℝ := fun k => (splitPerturbation (zs k).1).2 with hvk_def
                  have huconv : ∀ i, Tendsto (fun k => uk k i) atTop (𝓝 (u i)) := fun i =>
                    ((continuous_apply (Fin.castAdd (s * m) i)).tendsto w).comp hw
                  have hvconv : ∀ i j, Tendsto (fun k => vk k i j) atTop (𝓝 (v i j)) := fun i j =>
                    ((continuous_apply (Fin.natAdd s (finProdFinEquiv (i, j)))).tendsto w).comp hw
                  have hvconv' : ∀ i, Tendsto (fun k => vk k i) atTop (𝓝 (v i)) := fun i =>
                    tendsto_pi_nhds.2 (hvconv i)
                  set qbar : Fin s → ℝ := p + u with hqbar_def
                  have hqconv : ∀ i, Tendsto (fun k => (pseq k + uk k) i) atTop (𝓝 (qbar i)) := fun i =>
                    (hpconv i).add (huconv i)
                  set G : Fin s → EReal := fun i => g (ξ i + v i, x) with hG_def
                  set H : Fin s → EReal := fun i => if 0 < qbar i then G i else min (G i) 0 with hH_def
                  have hglsc' : ∀ i, ∀ b < G i, ∀ᶠ k in atTop, b < g (ξseq k i + vk k i, (zs k).2) := by
                    intro i b hb
                    have hpt : Tendsto (fun k => (ξseq k i + vk k i, (zs k).2)) atTop
                        (𝓝 (ξ i + v i, x)) := ((hξconv' i).add (hvconv' i)).prodMk_nhds hx
                    exact hpt.eventually (hglsc _ b hb)
                  have hHle : ∀ i, H i ≤ G i := by
                    intro i
                    simp only [hH_def]
                    split_ifs
                    · exact le_rfl
                    · exact min_le_left _ _
                  have hGne : ∀ i, G i ≠ ⊥ := fun i => hg.2 _
                  have hHne : ∀ i, H i ≠ ⊥ := by
                    intro i
                    simp only [hH_def]
                    split_ifs
                    · exact hGne i
                    · intro h
                      rcases min_choice (G i) 0 with h' | h' <;> rw [h'] at h
                      · exact hGne i h
                      · exact EReal.zero_ne_bot h
                  have hHtop : ∀ i, ¬ 0 < qbar i → H i ≠ ⊤ := by
                    intro i hq
                    simp only [hH_def, if_neg hq]
                    exact ne_top_of_le_ne_top EReal.zero_ne_top (min_le_right _ _)
                  have hmulconv : ∀ i, Tendsto (fun k => (((pseq k + uk k) i : ℝ) : EReal) *
                      min (g (ξseq k i + vk k i, (zs k).2)) (H i)) atTop (𝓝 ((qbar i : EReal) * H i)) := by
                    intro i
                    have h1 : Tendsto (fun k => (((pseq k + uk k) i : ℝ) : EReal)) atTop
                        (𝓝 (qbar i : EReal)) := (continuous_coe_real_ereal.tendsto _).comp (hqconv i)
                    have h2 := hmin (fun k => g (ξseq k i + vk k i, (zs k).2)) (G i) (H i) (hHle i)
                      (hglsc' i)
                    refine (EReal.continuousAt_mul ?_ ?_ ?_ ?_).tendsto.comp (h1.prodMk_nhds h2)
                    · exact Or.inr (hHne i)
                    · by_cases hq : 0 < qbar i
                      · left; show ((qbar i : ℝ) : EReal) ≠ 0; exact_mod_cast hq.ne'
                      · exact Or.inr (hHtop i hq)
                    · exact Or.inl (EReal.coe_ne_bot _)
                    · exact Or.inl (EReal.coe_ne_top _)
                  have hprodne : ∀ i, (qbar i : EReal) * H i ≠ ⊥ := by
                    intro i
                    rw [EReal.mul_ne_bot]
                    refine ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hHne i), Or.inl (EReal.coe_ne_top _), ?_⟩
                    by_cases hq : 0 < qbar i
                    · left; exact_mod_cast hq.le
                    · exact Or.inr (hHtop i hq)
                  have hS := hsum Finset.univ (fun i k => (((pseq k + uk k) i : ℝ) : EReal) *
                      min (g (ξseq k i + vk k i, (zs k).2)) (H i)) (fun i => (qbar i : EReal) * H i)
                      hprodne hmulconv
                  have hf0min : Tendsto (fun k => min (f0 (zs k).2) (f0 x)) atTop (𝓝 (f0 x)) :=
                    hmin _ (f0 x) (f0 x) le_rfl (fun b hb => hx.eventually (hf0lsc x b hb))
                  set L : ℕ → EReal := fun k => min (f0 (zs k).2) (f0 x) + ∑ i, (((pseq k + uk k) i : ℝ) : EReal) *
                      min (g (ξseq k i + vk k i, (zs k).2)) (H i) with hL_def
                  set Lval : EReal := f0 x + ∑ i, (qbar i : EReal) * H i with hLval_def
                  have hLconv : Tendsto L atTop (𝓝 Lval) :=
                    (EReal.continuousAt_add (Or.inr hS.2) (Or.inl (hf0.2 x))).tendsto.comp
                      (hf0min.prodMk_nhds hS.1)
                  have hLne : Lval ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hf0.2 x, hS.2⟩
                  set P : ℕ → ℝ := fun k => 1 / 2 * θ k * euclidNorm (uk k) ^ 2 +
                      1 / 2 * lam k * ∑ i, ∑ j, vk k i j ^ 2 with hP_def
                  have hP0 : ∀ k, 0 ≤ P k := fun k =>
                    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hθ0 k)) (sq_nonneg _))
                      (mul_nonneg (mul_nonneg (by norm_num) (hlam0 k))
                        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))
                  have hbound : ∀ k, L k + (P k : EReal) ≤ F k (zs k) := by
                    intro k
                    show _ ≤ supportApprox f0 g (pseq k) (ξseq k) (θ k) (lam k) (zs k)
                    unfold supportApprox
                    simp only []
                    split_ifs with hin
                    · unfold expObjective
                      refine add_le_add (add_le_add (min_le_left _ _) (Finset.sum_le_sum fun i _ => ?_)) le_rfl
                      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by exact_mod_cast hin.1 i)
                    · exact le_top
                  have hliminf : liminf (fun k => L k + (P k : EReal)) atTop ≤
                      liminf (fun k => F k (zs k)) atTop :=
                    liminf_le_liminf (Eventually.of_forall hbound)
                  refine le_trans ?_ hliminf
                  by_cases hw0 : w = 0
                  · have hu0 : u = 0 := by
                      funext i; simp [hu_def, hw0, splitPerturbation]
                    have hv0 : v = 0 := by
                      funext i j; simp [hv_def, hw0, splitPerturbation]
                    have hval : f (w, x) = Lval := by
                      simp only [f, trivialRockafellian, hw0, if_true]
                      simp only [φ, expObjective, hLval_def]
                      congr 1
                      refine Finset.sum_congr rfl fun i _ => ?_
                      have hqi : qbar i = p i := by simp [hqbar_def, hu0]
                      have hGi : G i = g (ξ i, x) := by simp [hG_def, hv0]
                      simp only [hH_def, hqi]
                      by_cases hpi : 0 < p i
                      · rw [if_pos hpi, hGi]
                      · have : p i = 0 := le_antisymm (not_lt.1 hpi) (hp.1 i)
                        rw [if_neg hpi, this]
                        simp
                    rw [hval, ← hLconv.liminf_eq]
                    exact liminf_le_liminf (Eventually.of_forall fun k =>
                      le_add_of_nonneg_right (by exact_mod_cast hP0 k))
                  · have huv : u ≠ 0 ∨ v ≠ 0 := by
                      by_contra hcon
                      push Not at hcon
                      apply hw0
                      funext j
                      refine Fin.addCases (fun i => ?_) (fun t => ?_) j
                      · have := congrFun hcon.1 i
                        simpa [hu_def, splitPerturbation] using this
                      · have := congrFun (congrFun hcon.2 (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
                        simpa only [hv_def, splitPerturbation, Prod.mk.eta, Equiv.apply_symm_apply,
                          Pi.zero_apply] using this
                    have hSu : Tendsto (fun k => ∑ i, uk k i ^ 2) atTop (𝓝 (∑ i, u i ^ 2)) :=
                      tendsto_finsetSum _ fun i _ => (huconv i).pow 2
                    have hSv : Tendsto (fun k => ∑ i, ∑ j, vk k i j ^ 2) atTop (𝓝 (∑ i, ∑ j, v i j ^ 2)) :=
                      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hvconv i j).pow 2
                    have hPe : ∀ k, P k = 1 / 2 * θ k * ∑ i, uk k i ^ 2 +
                        1 / 2 * lam k * ∑ i, ∑ j, vk k i j ^ 2 := fun k => by
                      simp only [hP_def, hE]
                    have hθk : ∀ k, 0 ≤ θ k * ∑ i, uk k i ^ 2 := fun k =>
                      mul_nonneg (hθ0 k) (Finset.sum_nonneg fun i _ => sq_nonneg _)
                    have hlk : ∀ k, 0 ≤ lam k * ∑ i, ∑ j, vk k i j ^ 2 := fun k =>
                      mul_nonneg (hlam0 k)
                        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
                    have hPtop : Tendsto P atTop atTop := by
                      rcases huv with hu | hv
                      · have hpos : 0 < ∑ i, u i ^ 2 := by
                          obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
                          exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
                            (Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _)
                              (Finset.mem_univ i))
                        have h1 := (hθ.atTop_mul_pos hpos hSu).const_mul_atTop (by norm_num : (0:ℝ) < 1 / 2)
                        refine tendsto_atTop_mono (fun k => ?_) h1
                        rw [hPe k]
                        nlinarith [hlk k]
                      · have hpos : 0 < ∑ i, ∑ j, v i j ^ 2 := by
                          obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
                          obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
                          refine lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) ?_
                          calc v i j ^ 2 ≤ ∑ j, v i j ^ 2 :=
                                Finset.single_le_sum (f := fun j => v i j ^ 2) (fun j _ => sq_nonneg _)
                                  (Finset.mem_univ j)
                            _ ≤ ∑ i, ∑ j, v i j ^ 2 :=
                                Finset.single_le_sum (f := fun i => ∑ j, v i j ^ 2)
                                  (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
                        have h1 := (hlam.atTop_mul_pos hpos hSv).const_mul_atTop (by norm_num : (0:ℝ) < 1 / 2)
                        refine tendsto_atTop_mono (fun k => ?_) h1
                        rw [hPe k]
                        nlinarith [hθk k]
                    obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.2 hLne)
                    have hLev : ∀ᶠ k in atTop, (c : EReal) < L k := hLconv.eventually (lt_mem_nhds hc2)
                    have hLP : Tendsto (fun k => L k + (P k : EReal)) atTop (𝓝 ⊤) := by
                      rw [EReal.tendsto_nhds_top_iff_real]
                      intro b
                      filter_upwards [hLev, hPtop.eventually_ge_atTop (b - c + 1)] with k hk1 hk2
                      calc (b : EReal) < ((c + P k : ℝ) : EReal) := by
                            exact_mod_cast (show b < c + P k by linarith)
                        _ = (c : EReal) + (P k : EReal) := EReal.coe_add _ _
                        _ ≤ L k + (P k : EReal) := add_le_add hk1.le le_rfl
                    rw [hLP.liminf_eq]
                    exact le_top
                · by_cases hw0 : w = 0
                  · let W : ℕ → Fin (s + s * m) → ℝ := fun k => Fin.append (p - pseq k)
                      (fun t => ξ (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 -
                        ξseq k (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
                    have hsplit : ∀ k, splitPerturbation (W k) = (p - pseq k, ξ - ξseq k) := by
                      intro k
                      ext i
                      · simp [splitPerturbation, W, Fin.append_left]
                      · simp only [splitPerturbation, W, Fin.append_right, Equiv.symm_apply_apply]
                        rfl
                    refine ⟨fun k => (W k, x), ?_, ?_⟩
                    · rw [hw0]
                      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
                      rw [tendsto_pi_nhds]
                      intro j
                      refine Fin.addCases (fun i => ?_) (fun t => ?_) j
                      · simp only [W, Fin.append_left, Pi.sub_apply, Pi.zero_apply]
                        simpa using (tendsto_const_nhds (x := p i)).sub (hpconv i)
                      · simp only [W, Fin.append_right, Pi.zero_apply]
                        simpa using (tendsto_const_nhds (x := ξ (finProdFinEquiv.symm t).1
                          (finProdFinEquiv.symm t).2)).sub
                          (hξconv (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
                    · set Q : ℕ → ℝ := fun k => 1 / 2 * θ k * euclidNorm (p - pseq k) ^ 2 +
                        1 / 2 * lam k * ∑ i, ∑ j, (ξ - ξseq k) i j ^ 2 with hQ_def
                      have hF : ∀ k, F k (W k, x) = φ x + ((Q k : ℝ) : EReal) := by
                        intro k
                        show supportApprox f0 g (pseq k) (ξseq k) (θ k) (lam k) (W k, x) = _
                        unfold supportApprox
                        dsimp only
                        rw [hsplit k]
                        rw [if_pos (by simpa using hp)]
                        simp [φ, expObjective, hQ_def]
                      have hQ : Tendsto Q atTop (𝓝 0) := by
                        have e1 : ∀ k, euclidNorm (p - pseq k) ^ 2 = euclidNorm (pseq k - p) ^ 2 := by
                          intro k
                          rw [hE, hE]
                          refine Finset.sum_congr rfl fun i _ => ?_
                          simp only [Pi.sub_apply]
                          ring
                        have e2 : ∀ k, ∑ i, ∑ j, (ξ - ξseq k) i j ^ 2 = ∑ i, ∑ j, (ξseq k i j - ξ i j) ^ 2 := by
                          intro k
                          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                          simp only [Pi.sub_apply]
                          ring
                        have := (hpθ.const_mul (1 / 2)).add (hξlam.const_mul (1 / 2))
                        simp only [mul_zero, add_zero] at this
                        refine this.congr (fun k => ?_)
                        simp only [hQ_def, e1, e2]
                        ring
                      have hT : Tendsto (fun k => F k (W k, x)) atTop (𝓝 (φ x)) := by
                        simp_rw [hF]
                        have h2 : Tendsto (fun k => ((Q k : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
                          (continuous_coe_real_ereal.tendsto _).comp hQ
                        have := (EReal.continuousAt_add (p := (φ x, ((0 : ℝ) : EReal)))
                          (Or.inr (EReal.coe_ne_bot 0)) (Or.inr (EReal.coe_ne_top 0))).tendsto.comp
                          ((tendsto_const_nhds (x := φ x)).prodMk_nhds h2)
                        simp only [EReal.coe_zero, add_zero] at this
                        exact this
                      rw [hT.limsup_eq, hw0]
                      simp [f, trivialRockafellian]
                  · refine ⟨fun _ => (w, x), tendsto_const_nhds, ?_⟩
                    simp [f, trivialRockafellian, hw0]
              exact ⟨hepi, fun hne ybar => ⟨f, hpart2 hne ybar, hepi⟩⟩
