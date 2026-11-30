-- Prove2me | solution 1 for HierADA.theorem_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:21:10.448184+00:00
-- url     : https://prove2.me/submissions/ae08c598-f4e5-46f5-9e47-a6afbbee7395

import Theorems.hex_58.hex_e2.Thm_HADA_vecMeas_isProb
import Theorems.hex_8e.hex_55.Thm_HADA_noiseMeas_isProb
import Theorems.hex_3d.hex_2c.Thm_HADA_seed_measurableSet
import Theorems.hex_06.hex_9f.Thm_HADA_seed_measurable
import Theorems.hex_50.hex_a3.Thm_HADA_dlap_shift
import Theorems.hex_46.hex_dd.Thm_HADA_vecMeas_singleton
import Theorems.hex_aa.hex_d4.Thm_HADA_aboveThreshold_ratio
import Theorems.hex_91.hex_05.Thm_HADA_answer_ratio
import Theorems.hex_d7.hex_07.Thm_HADA_noise_tail
import Theorems.hex_70.hex_12.Thm_HADA_refWeights
import Theorems.hex_6d.hex_71.Thm_HADA_anchor_uniform
import Theorems.hex_65.hex_1f.Thm_HADA_accuracy
import Definitions.hex_bd.hex_8a.Def_HADA_Defs
import Theorems.hex_dd.hex_a2.Thm_HADA_block_dp
import Theorems.hex_8b.hex_38.Thm_HADA_mem_pubT
import Theorems.hex_cc.hex_51.Thm_HADA_interaction_eq
import Theorems.hex_c1.hex_69.Thm_HADA_param_facts
import Theorems.hex_a1.hex_fa.Thm_HADA_NOf_le
import Definitions.hex_5a.hex_f3.Def_HierADA_failureProb
import Mathlib
import Definitions.hex_f3.hex_66.Def_IsRandomnessNecessaryADA_Plain_Protocol
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_46.hex_c5.Def_HierADA_RandMechanism
set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
theorem main_iid_eq_prod {X : Type} (P : PMF X) : ∀ (n : ℕ) (s : Fin n → X),
    iid P n s = ∏ i, P (s i)
  | 0, s => by
    simp only [iid, Finset.univ_eq_empty, Finset.prod_empty]
    rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
  | n + 1, s => by
    rw [iid, PMF.bind_apply, tsum_eq_single (s 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail s)]
      · rw [if_pos (Fin.cons_self_tail s).symm, main_iid_eq_prod P n, Fin.prod_univ_succ]
        rfl
      · intro t ht
        split_ifs with h
        · exact absurd (by rw [h]; rfl) ht
        · rfl
    · intro x hx
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.mpr fun t => ?_)
      split_ifs with h
      · exact absurd (by rw [h]; simp) hx
      · rfl
theorem main_iid_sum {X : Type} [Fintype X] (P : PMF X) (n : ℕ) :
    ∑ s : Fin n → X, iid P n s = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  exact PMF.tsum_coe _
noncomputable def main_bm {X : Type} (P : PMF X) {p : ℕ} (n : Fin p → ℕ)
    (S : (j : Fin p) → Fin (n j) → X) : ENNReal :=
  ∏ j, iid P (n j) (S j)
theorem main_bm_sum {X : Type} [Fintype X] (P : PMF X) {p : ℕ} (n : Fin p → ℕ) :
    ∑ S : (j : Fin p) → Fin (n j) → X, main_bm P n S = 1 := by
  unfold main_bm
  rw [← Fintype.prod_sum (fun j (x : Fin (n j) → X) => iid P (n j) x)]
  simp [main_iid_sum]
def main_blockEquiv {X : Type} {p : ℕ} (n : Fin p → ℕ) :
    (Fin (∑ j, n j) → X) ≃ ((j : Fin p) → Fin (n j) → X) where
  toFun s := fun j i => s (finSigmaFinEquiv ⟨j, i⟩)
  invFun S := fun x => S (finSigmaFinEquiv.symm x).1 (finSigmaFinEquiv.symm x).2
  left_inv s := by
    funext x
    simp
  right_inv S := by
    funext j i
    show S _ _ = S j i
    have h := Equiv.symm_apply_apply finSigmaFinEquiv ⟨j, i⟩
    generalize finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, i⟩) = q at h ⊢
    subst h; rfl
theorem main_iid_blocks {X : Type} (P : PMF X) {p : ℕ} (n : Fin p → ℕ)
    (s : Fin (∑ j, n j) → X) :
    iid P (∑ j, n j) s = main_bm P n (main_blockEquiv n s) := by
  unfold main_bm
  rw [main_iid_eq_prod]
  simp_rw [main_iid_eq_prod]
  rw [← Equiv.prod_comp finSigmaFinEquiv, Fintype.prod_sigma]
  rfl
theorem main_sum_blocks {X : Type} [Fintype X] (P : PMF X) {p : ℕ} (n : Fin p → ℕ)
    (g : ((j : Fin p) → Fin (n j) → X) → ENNReal) :
    ∑ s : Fin (∑ j, n j) → X, iid P (∑ j, n j) s * g (main_blockEquiv n s) =
      ∑ S, main_bm P n S * g S := by
  apply Fintype.sum_equiv (main_blockEquiv n)
  intro s
  rw [main_iid_blocks]
theorem main_bm_update {X : Type} (P : PMF X) {p : ℕ} (n : Fin p → ℕ)
    (S : (j : Fin p) → Fin (n j) → X) (j : Fin p) (y : Fin (n j) → X) :
    main_bm P n (Function.update S j y) * iid P (n j) (S j) =
      main_bm P n S * iid P (n j) y := by
  unfold main_bm
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j (fun j => iid P (n j) (S j))]
  have hc : ∏ i ∈ ({j}ᶜ : Finset (Fin p)), iid P (n i) (Function.update S j y i) =
      ∏ i ∈ ({j}ᶜ : Finset (Fin p)), iid P (n i) (S i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have : i ≠ j := by simpa using hi
    rw [Function.update_of_ne this]
  rw [hc, Function.update_self]
  ring
theorem main_mix_identity {X : Type} [Fintype X] (P : PMF X) {p : ℕ} (n : Fin p → ℕ)
    (j : Fin p) (G : ((j : Fin p) → Fin (n j) → X) → (Fin (n j) → X) → ENNReal) :
    ∑ S, main_bm P n S * G S (S j) =
      ∑ x : Fin (n j) → X, iid P (n j) x * ∑ S, main_bm P n S * G (Function.update S j x) x := by
  let e : (Fin (n j) → X) × ((j : Fin p) → Fin (n j) → X) ≃
      ((j : Fin p) → Fin (n j) → X) × (Fin (n j) → X) :=
    { toFun := fun q => (Function.update q.2 j q.1, q.2 j)
      invFun := fun q => (q.1 j, Function.update q.1 j q.2)
      left_inv := by
        intro q
        simp
      right_inv := by
        intro q
        simp }
  have h1 : ∑ x : Fin (n j) → X, iid P (n j) x * ∑ S, main_bm P n S * G (Function.update S j x) x
      = ∑ q : (Fin (n j) → X) × ((j : Fin p) → Fin (n j) → X),
          iid P (n j) q.1 * main_bm P n q.2 * G (Function.update q.2 j q.1) q.1 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  rw [h1]
  rw [Fintype.sum_equiv e _ (fun q => main_bm P n q.1 * iid P (n j) q.2 * G q.1 (q.1 j))]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro S _
    dsimp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, main_iid_sum, mul_one]
  · intro q
    simp only [e, Equiv.coe_fn_mk, Function.update_self]
    rw [main_bm_update P n q.2 j q.1]
    ring
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
theorem main_seed_isProb (prm : Prm) : IsProbabilityMeasure (seedMeas prm) :=
  noiseMeas_isProb _ _ _
noncomputable def main_Mj {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (Q : List ℤ → StatisticalQuery X) (j : Fin prm.p) (x : Fin (prm.n j) → X) :
    Measure (Hist (Comp prm)) :=
  Measure.sum (fun S : (j : Fin prm.p) → Fin (prm.n j) → X =>
    main_bm P prm.n S • Measure.map (trans prm (Function.update S j x) Q) (seedMeas prm))
theorem main_Mj_apply {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (Q : List ℤ → StatisticalQuery X) (j : Fin prm.p) (x : Fin (prm.n j) → X)
    (A : Set (Hist (Comp prm))) :
    main_Mj prm P Q j x A =
      ∑ S, main_bm P prm.n S * seedMeas prm (trans prm (Function.update S j x) Q ⁻¹' A) := by
  unfold main_Mj
  rw [Measure.sum_apply _ (MeasurableSpace.measurableSet_top), tsum_fintype]
  apply Finset.sum_congr rfl
  intro S _
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (seed_measurable _ _ _) (MeasurableSpace.measurableSet_top)]
theorem main_Mj_isProb {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (Q : List ℤ → StatisticalQuery X) (j : Fin prm.p) (x : Fin (prm.n j) → X) :
    IsProbabilityMeasure (main_Mj prm P Q j x) := by
  constructor
  rw [main_Mj_apply]
  have hμ := main_seed_isProb prm
  simp only [Set.preimage_univ, measure_univ, mul_one]
  exact main_bm_sum P prm.n
theorem main_Mj_dp {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (Q : List ℤ → StatisticalQuery X) (j : Fin prm.p) (ε δ : ℝ)
    (h : ∀ S : (j : Fin prm.p) → Fin (prm.n j) → X,
      ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors
        (fun s => Measure.map (trans prm (Function.update S j s) Q) (seedMeas prm)) ε δ) :
    ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors (main_Mj prm P Q j) ε δ := by
  intro x x' hxx' A hA
  rw [main_Mj_apply, main_Mj_apply]
  have hμ := main_seed_isProb prm
  calc ∑ S, main_bm P prm.n S * seedMeas prm (trans prm (Function.update S j x) Q ⁻¹' A)
      ≤ ∑ S, main_bm P prm.n S * (ENNReal.ofReal (Real.exp ε) *
          seedMeas prm (trans prm (Function.update S j x') Q ⁻¹' A) + ENNReal.ofReal δ) := by
        apply Finset.sum_le_sum
        intro S _
        apply mul_le_mul_right
        have := h S x x' hxx' A hA
        rwa [Measure.map_apply (seed_measurable _ _ _) hA,
          Measure.map_apply (seed_measurable _ _ _) hA] at this
    _ = ENNReal.ofReal (Real.exp ε) *
          ∑ S, main_bm P prm.n S * seedMeas prm (trans prm (Function.update S j x') Q ⁻¹' A) +
        ENNReal.ofReal δ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, main_bm_sum, one_mul,
          Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro S _
        ring
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
noncomputable def main_badT {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (Q : List ℤ → StatisticalQuery X) (ε : ℝ) (j : Fin prm.p) (x : Fin (prm.n j) → X) :
    Set (Hist (Comp prm)) :=
  {T | ¬ ∃ u ∈ NondualOpt.cappedSimplex (prm.n j) 8, HierADA.penalty (prm.n j) u ≤ ε ^ 2 ∧
    ∀ t : Fin prm.k, |∑ i, u i * (Q ((fold T).ans.take t) (x i) : ℝ) -
      populationMean P (Q ((fold T).ans.take t))| ≤ prm.τ / 64}
theorem main_err_subset {X : Type} [Fintype X] (prm : Prm) (P : PMF X) (A : Analyst X) (β : ℝ)
    (ε : ℕ → ℝ)
    (hp : 2 ≤ prm.p) (hτ : 0 < prm.τ) (h4 : 4 * prm.p * prm.τ ≤ β) (hγ : 0 < prm.γ)
    (hγτ : prm.γ ≤ prm.τ / 64)
    (hB : ∀ e, e + 1 < prm.p → prm.B e = ⌈32 / ((4 : ℝ) ^ e * prm.τ ^ 2)⌉₊)
    (hBmax : ∀ e, e + 1 < prm.p → prm.B e ≤ prm.Bmax)
    (hF : ((2 * prm.p - 1 : ℕ) : ℝ) * (prm.k + 16 / prm.τ ^ 2 + 1) < prm.F)
    (hn : ∀ j, 1 ≤ prm.n j)
    (hεl : ∀ j : Fin prm.p, j.val + 1 < prm.p → ε j = 1 / (2 ^ j.val * Real.sqrt prm.p))
    (hεa : ∀ j : Fin prm.p, j.val + 1 = prm.p → ε j = prm.τ / 512)
    (s : Fin (∑ j, prm.n j) → X) :
    {ω : Seed prm | interaction (mech prm ω) A s prm.k ∈ errorEvent P β} ⊆
      {ω | ∃ c i, (prm.τ / 64) / prm.γ < |(ω c i : ℝ)|} ∪
      ⋃ j : Fin prm.p, trans prm (blocksOf prm s) (QA prm.γ A) ⁻¹'
        main_badT prm P (QA prm.γ A) (ε j) j (blocksOf prm s j) := by
  intro ω hω
  by_contra hc
  rw [Set.mem_union, not_or] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hnoise : ∀ c i, prm.γ * |(ω c i : ℝ)| ≤ prm.τ / 64 := by
    intro c i
    have h : ¬ (prm.τ / 64) / prm.γ < |(ω c i : ℝ)| := fun h => hc1 ⟨c, i, h⟩
    rw [not_lt, le_div_iff₀ hγ] at h
    linarith
  have hg : ∀ j : Fin prm.p, ∃ u ∈ NondualOpt.cappedSimplex (prm.n j) 8,
      HierADA.penalty (prm.n j) u ≤ (ε j) ^ 2 ∧
      ∀ t : Fin prm.k,
        |∑ i, u i * (QA prm.γ A ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t)
          (blocksOf prm s j i) : ℝ) -
        populationMean P (QA prm.γ A
          ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t))| ≤ prm.τ / 64 := by
    intro j
    by_contra hj
    exact hc2 (Set.mem_iUnion.2 ⟨j, hj⟩)
  have href : ∀ j : Fin prm.p, j.val + 1 < prm.p →
      ∃ u ∈ NondualOpt.cappedSimplex (prm.n j) 8,
        HierADA.penalty (prm.n j) u ≤ (1 / (2 ^ j.val * Real.sqrt prm.p)) ^ 2 ∧
        ∀ t < prm.k,
          |∑ i, u i * (QA prm.γ A ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t)
            (blocksOf prm s j i) : ℝ) -
          populationMean P (QA prm.γ A
            ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t))| ≤ prm.τ / 64 := by
    intro j hj
    obtain ⟨u, hu, hpen, hacc⟩ := hg j
    rw [hεl j hj] at hpen
    exact ⟨u, hu, hpen, fun t ht => hacc ⟨t, ht⟩⟩
  have hanchor : ∀ j : Fin prm.p, j.val + 1 = prm.p → ∀ t < prm.k,
      |∑ i, (1 / (prm.n j : ℝ)) *
          (QA prm.γ A ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t)
            (blocksOf prm s j i) : ℝ) -
        populationMean P (QA prm.γ A
          ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t))| ≤ prm.τ / 32 := by
    intro j hj t ht
    obtain ⟨u, hu, hpen, hacc⟩ := hg j
    rw [hεa j hj] at hpen
    exact anchor_uniform (prm.n j) (hn j) prm.τ hτ u hu hpen
      (fun i => (QA prm.γ A ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t)
        (blocksOf prm s j i) : ℝ))
      (fun i => ⟨(QA prm.γ A ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t)
        (blocksOf prm s j i)).2.1,
        (QA prm.γ A ((fold (trans prm (blocksOf prm s) (QA prm.γ A) ω)).ans.take t)
        (blocksOf prm s j i)).2.2⟩) _ (hacc ⟨t, ht⟩)
  obtain ⟨hlen, hacc⟩ := accuracy prm P (blocksOf prm s) (QA prm.γ A) ω hp hτ hγ hγτ hB hBmax hF
    hn hnoise href hanchor
  have hω' : interaction (mech prm ω) A s prm.k ∈ errorEvent P β := hω
  rw [interaction_eq prm A s ω hlen] at hω'
  obtain ⟨qa, hqa, hlt⟩ := hω'
  obtain ⟨t, ht, rfl⟩ := mem_pubT _ _ _ qa hqa
  have := hacc t ht
  dsimp only at hlt
  linarith
theorem main_block {X : Type} [Fintype X] (prm : Prm) (P : PMF X)
    (Q : List ℤ → StatisticalQuery X) (j : Fin prm.p) (ε ξ' δ : ℝ)
    (hσ : 1 ≤ prm.σ) (hγ : 0 < prm.γ) (hn : 1 ≤ prm.n j)
    (hbud : eps0 prm j * Real.sqrt (2 * compCount prm j * Real.log (1 / δ)) +
        compCount prm j * eps0 prm j ^ 2 / 2 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hτ0 : 0 < prm.τ / 64) (hτ1 : prm.τ / 64 < 1)
    (hξ0 : 0 < ξ') (hξ1 : ξ' < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : δ ≤ prm.τ / 64 * ξ' / 64)
    (hr : 1024 / (prm.τ / 64) ^ 2 * Real.log (8 * ((prm.k : ℝ) + 1) / ξ') ≤ prm.n j) :
    ∑ s : Fin (∑ j, prm.n j) → X, iid P (∑ j, prm.n j) s *
      seedMeas prm (trans prm (blocksOf prm s) Q ⁻¹' main_badT prm P Q ε j (blocksOf prm s j)) ≤
      ENNReal.ofReal ξ' := by
  have h1 : ∑ s : Fin (∑ j, prm.n j) → X, iid P (∑ j, prm.n j) s *
      seedMeas prm (trans prm (blocksOf prm s) Q ⁻¹' main_badT prm P Q ε j (blocksOf prm s j)) =
      ∑ S, main_bm P prm.n S * seedMeas prm (trans prm S Q ⁻¹' main_badT prm P Q ε j (S j)) :=
    main_sum_blocks P prm.n (fun S => seedMeas prm (trans prm S Q ⁻¹' main_badT prm P Q ε j (S j)))
  have h2 := main_mix_identity P prm.n j
    (fun S x => seedMeas prm (trans prm S Q ⁻¹' main_badT prm P Q ε j x))
  have h3 : ∀ x, ∑ S, main_bm P prm.n S *
      seedMeas prm (trans prm (Function.update S j x) Q ⁻¹' main_badT prm P Q ε j x) =
      main_Mj prm P Q j x (main_badT prm P Q ε j x) := fun x => (main_Mj_apply _ _ _ _ _ _).symm
  rw [h1, h2]
  simp only [h3]
  exact refWeights (𝒯 := Hist (Comp prm)) P (prm.n j) prm.k ε (prm.τ / 64) ξ' δ hε0 hε1 hτ0 hτ1
    hξ0 hξ1 hδ0 hδ1 hδ hr (main_Mj prm P Q j) (main_Mj_isProb prm P Q j)
    (main_Mj_dp prm P Q j ε δ fun S => block_dp prm Q S j hσ hγ hn δ ε hδ0 hδ1 hbud)
    (fun t T => Q ((fold T).ans.take t))
theorem main_fail {X : Type} [Fintype X] (α ξ : ℝ) (k : ℕ) (hα0 : 0 < α) (hα : α ≤ 1 / 20)
    (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / 20) (hk : 1 ≤ k) (P : PMF X) (A : Analyst X) (β : ℝ)
    (hβ : α ≤ β) :
    HierADA.failureProb (seedMeas (mkPrm α ξ k)) (mech (mkPrm α ξ k)) P A β k ≤
      ENNReal.ofReal ξ := by
  obtain ⟨hp, hτ, h4, hγ, hγτ, hσ, hB, hBmax, hF, hn, hbud, hε01, hεl, hεa, hδ0, hδ1, hδ, hτ0,
    hτ1, hξp0, hξp1, hnj, hnoise⟩ := param_facts α ξ k hα0 hα hξ0 hξ hk
  set prm := mkPrm α ξ k with hprm
  have hkk : prm.k = k := rfl
  have hμ := main_seed_isProb prm
  unfold HierADA.failureProb
  rw [tsum_fintype (L := SummationFilter.unconditional _)]
  set Nz := seedMeas prm {ω | ∃ c i, (prm.τ / 64) / prm.γ < |(ω c i : ℝ)|} with hNz
  have hNz_le : Nz ≤ ENNReal.ofReal (ξ / (prm.p + 1)) := by
    refine le_trans (noise_tail (Comp prm) (prm.F + 1) prm.σ hσ ((prm.τ / 64) / prm.γ)
      (div_nonneg (by linarith) hγ.le)) (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    exact hnoise
  have hsub : ∀ s : Fin (∑ j, prm.n j) → X,
      seedMeas prm {ω | interaction (mech prm ω) A s k ∈ errorEvent P β} ≤
        Nz + ∑ j : Fin prm.p, seedMeas prm (trans prm (blocksOf prm s) (QA prm.γ A) ⁻¹'
          main_badT prm P (QA prm.γ A) (epsOf α j) j (blocksOf prm s j)) := by
    intro s
    refine le_trans (measure_mono (main_err_subset prm P A β (fun j => epsOf α j) hp hτ
      (by rw [h4]; exact hβ) hγ hγτ hB hBmax hF hn hεl hεa s)) ?_
    refine le_trans (measure_union_le _ _) (add_le_add le_rfl ?_)
    exact measure_iUnion_fintype_le _ _
  calc ∑ s : Fin (∑ j, prm.n j) → X, iid P (∑ j, prm.n j) s *
        seedMeas prm {ω | interaction (mech prm ω) A s k ∈ errorEvent P β}
      ≤ ∑ s : Fin (∑ j, prm.n j) → X, iid P (∑ j, prm.n j) s *
        (Nz + ∑ j : Fin prm.p, seedMeas prm (trans prm (blocksOf prm s) (QA prm.γ A) ⁻¹'
          main_badT prm P (QA prm.γ A) (epsOf α j) j (blocksOf prm s j))) := by
        apply Finset.sum_le_sum
        intro s _
        exact mul_le_mul_right (hsub s) _
    _ = (∑ s : Fin (∑ j, prm.n j) → X, iid P (∑ j, prm.n j) s) * Nz +
        ∑ j : Fin prm.p, ∑ s : Fin (∑ j, prm.n j) → X, iid P (∑ j, prm.n j) s *
          seedMeas prm (trans prm (blocksOf prm s) (QA prm.γ A) ⁻¹'
            main_badT prm P (QA prm.γ A) (epsOf α j) j (blocksOf prm s j)) := by
        simp_rw [mul_add, Finset.mul_sum]
        rw [Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        exact Finset.sum_comm
    _ ≤ 1 * ENNReal.ofReal (ξ / (prm.p + 1)) +
        ∑ j : Fin prm.p, ENNReal.ofReal (ξ / (prm.p + 1)) := by
        rw [main_iid_sum]
        refine add_le_add (mul_le_mul_right hNz_le _) (Finset.sum_le_sum fun j _ => ?_)
        exact main_block prm P (QA prm.γ A) j (epsOf α j) (ξ / (prm.p + 1)) (δOf α ξ) hσ hγ (hn j)
          (hbud j) (hε01 j).1 (hε01 j).2 hτ0 hτ1 hξp0 hξp1 hδ0 hδ1 hδ (hnj j)
    _ = ENNReal.ofReal ξ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have : (prm.p : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
theorem main_popMean_mem {X : Type} [Fintype X] (P : PMF X) (f : StatisticalQuery X) :
    0 ≤ populationMean P f ∧ populationMean P f ≤ 1 := by
  have hsum : ∑ x, (P x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top P x), ← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe]
    simp
  unfold populationMean
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (f x).2.1
  · calc ∑ x, (P x).toReal * (f x : ℝ) ≤ ∑ x, (P x).toReal * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (f x).2.2 ENNReal.toReal_nonneg
      _ = 1 := by simp [hsum]
theorem main_interaction_const {X : Type} {N : ℕ} (A : Analyst X) (s : Fin N → X) :
    ∀ (k : ℕ), ∀ qa ∈ interaction (fun (_ : Fin N → X) (_ : Transcript (StatisticalQuery X))
      (_ : StatisticalQuery X) => (1 / 2 : ℝ)) A s k, qa.2 = 1 / 2
  | 0 => by simp [interaction]
  | k + 1 => by
    intro qa hqa
    simp only [interaction, List.mem_append, List.mem_singleton] at hqa
    rcases hqa with h | h
    · exact main_interaction_const A s k qa h
    · rw [h]
theorem main_trivial (α ξ : ℝ) (hξ : 0 < ξ) (k : ℕ) (h : k = 0 ∨ 1 / 2 ≤ α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∀ (X : Type) [Fintype X], ∃ M : HierADA.RandMechanism Ω X 0,
        (∀ (P : PMF X) (A : Analyst X) (s : Fin 0 → X),
          MeasurableSet {ω | interaction (M ω) A s k ∈ errorEvent P α}) ∧
        ∀ (P : PMF X) (A : Analyst X), HierADA.failureProb μ M P A α k ≤ ENNReal.ofReal ξ := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun X _ => ?_⟩
  refine ⟨fun _ _ _ _ => 1 / 2, fun P A s => MeasurableSet.of_discrete, fun P A => ?_⟩
  have hempty : ∀ s : Fin 0 → X,
      {ω : Unit | interaction ((fun _ _ _ _ => (1 / 2 : ℝ)) ω : Mechanism X 0) A s k ∈
        errorEvent P α} = ∅ := by
    intro s
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hmem
    obtain ⟨qa, hqa, hlt⟩ := hmem
    rcases h with h | h
    · subst h; simp [interaction] at hqa
    · have h2 := main_interaction_const A s k qa hqa
      have hm := main_popMean_mem P qa.1
      rw [h2] at hlt
      have : |1 / 2 - populationMean P qa.1| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
      linarith
  unfold HierADA.failureProb
  simp only [hempty, measure_empty, mul_zero, tsum_zero]
  exact zero_le
end HADA

set_option autoImplicit false
namespace HADA
theorem main_arith (C0 Nr α ξ : ℝ) (k : ℕ) (hα0 : 0 < α) (hα : α < 1 / 2) (hξ0 : 0 < ξ)
    (hξ : ξ < 1) (hk : 1 ≤ k)
    (hN : Nr ≤ C0 * (Real.sqrt k / min α (1 / 20) + 1 / min α (1 / 20) ^ 2) *
      Real.log (k / (min α (1 / 20) * min ξ (1 / 20))) ^ 5) :
    Nr ≤ (max C0 0 * 100 * 9 ^ 5) * (Real.sqrt k / α + 1 / α ^ 2) *
      Real.log (k / (α * ξ)) ^ 5 := by
  set a' := min α (1 / 20) with ha'
  set x' := min ξ (1 / 20) with hx'
  have ha'0 : 0 < a' := lt_min hα0 (by norm_num)
  have hx'0 : 0 < x' := lt_min hξ0 (by norm_num)
  have ha'1 : a' ≤ 1 / 20 := min_le_right _ _
  have hx'1 : x' ≤ 1 / 20 := min_le_right _ _
  have ha'ge : α / 10 ≤ a' := by
    rw [ha']; apply le_min <;> [linarith; linarith]
  have hx'ge : ξ / 20 ≤ x' := by
    rw [hx']; apply le_min <;> [linarith; linarith]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hinv : 1 / a' ≤ 10 / α := by
    rw [div_le_div_iff₀ ha'0 hα0]; linarith
  have hA' : Real.sqrt k / a' + 1 / a' ^ 2 ≤ 100 * (Real.sqrt k / α + 1 / α ^ 2) := by
    have h1 : Real.sqrt k / a' ≤ 10 * (Real.sqrt k / α) := by
      have := mul_le_mul_of_nonneg_left hinv hsk
      calc Real.sqrt k / a' = Real.sqrt k * (1 / a') := by ring
        _ ≤ Real.sqrt k * (10 / α) := this
        _ = 10 * (Real.sqrt k / α) := by ring
    have h2 : 1 / a' ^ 2 ≤ 100 * (1 / α ^ 2) := by
      have : 1 / a' ^ 2 = (1 / a') ^ 2 := by ring
      have : 100 * (1 / α ^ 2) = (10 / α) ^ 2 := by ring
      have h0 : 0 ≤ 1 / a' := by positivity
      nlinarith [hinv]
    have : 0 ≤ Real.sqrt k / α := by positivity
    nlinarith
  have hA'0 : 0 ≤ Real.sqrt k / a' + 1 / a' ^ 2 := by positivity
  have hαξ : α * ξ < 1 / 2 := by nlinarith
  have hℓ : Real.log 2 ≤ Real.log (k / (α * ξ)) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hℓ'0 : 0 ≤ Real.log (k / (a' * x')) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hprod : α * ξ / 200 ≤ a' * x' := by
    have := mul_le_mul ha'ge hx'ge (by positivity) ha'0.le
    linarith
  have hℓ' : Real.log (k / (a' * x')) ≤ 9 * Real.log (k / (α * ξ)) := by
    have h1 : Real.log (k / (a' * x')) ≤ Real.log (200 * (k / (α * ξ))) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have : 200 * (k / (α * ξ)) * (a' * x') ≥ 200 * (k / (α * ξ)) * (α * ξ / 200) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      have h3 : 200 * (k / (α * ξ)) * (α * ξ / 200) = k := by field_simp
      linarith
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h200 : Real.log 200 ≤ 8 * Real.log 2 := by
      rw [← Real.log_rpow (by norm_num)]
      apply Real.log_le_log (by norm_num); norm_num
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hℓ5 : Real.log (k / (a' * x')) ^ 5 ≤ 9 ^ 5 * Real.log (k / (α * ξ)) ^ 5 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hℓ'0 hℓ' 5
  have hC : C0 ≤ max C0 0 := le_max_left _ _
  have hC0 : 0 ≤ max C0 0 := le_max_right _ _
  calc Nr ≤ C0 * (Real.sqrt k / a' + 1 / a' ^ 2) * Real.log (k / (a' * x')) ^ 5 := hN
    _ ≤ max C0 0 * (Real.sqrt k / a' + 1 / a' ^ 2) * Real.log (k / (a' * x')) ^ 5 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hℓ'0 5)
        exact mul_le_mul_of_nonneg_right hC hA'0
    _ ≤ max C0 0 * (100 * (Real.sqrt k / α + 1 / α ^ 2)) * (9 ^ 5 * Real.log (k / (α * ξ)) ^ 5) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA' hC0) hℓ5 (pow_nonneg hℓ'0 5)
        positivity
    _ = (max C0 0 * 100 * 9 ^ 5) * (Real.sqrt k / α + 1 / α ^ 2) *
          Real.log (k / (α * ξ)) ^ 5 := by ring
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
theorem main_3_8 :
    ∃ C : ℝ, ∀ α ξ : ℝ, 0 < α → α < 1 → 0 < ξ → ξ < 1 → ∀ k : ℕ,
      ∃ N : ℕ, (N : ℝ) ≤ C * (Real.sqrt k / α + 1 / α ^ 2) * Real.log (k / (α * ξ)) ^ 5 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∀ (X : Type) [Fintype X], ∃ M : HierADA.RandMechanism Ω X N,
          (∀ (P : PMF X) (A : Analyst X) (s : Fin N → X),
            MeasurableSet {ω | interaction (M ω) A s k ∈ errorEvent P α}) ∧
          ∀ (P : PMF X) (A : Analyst X), HierADA.failureProb μ M P A α k ≤ ENNReal.ofReal ξ := by
  obtain ⟨C0, hC0⟩ := NOf_le
  refine ⟨max C0 0 * 100 * 9 ^ 5, ?_⟩
  intro α ξ hα0 hα1 hξ0 hξ1 k
  have hCnn : 0 ≤ max C0 0 * 100 * 9 ^ 5 :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (by norm_num)) (by norm_num)
  by_cases htriv : k = 0 ∨ 1 / 2 ≤ α
  · refine ⟨0, ?_, main_trivial α ξ hξ0 k htriv⟩
    have hL : 0 ≤ Real.log (k / (α * ξ)) := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · simp [hk]
      · apply Real.log_nonneg
        rw [le_div_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
    rw [Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hCnn (by positivity)) (pow_nonneg hL 5)
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (fun h => htriv (Or.inl h))
    have hα2 : α < 1 / 2 := lt_of_not_ge (fun h => htriv (Or.inr h))
    have ha0 : 0 < min α (1 / 20) := lt_min hα0 (by norm_num)
    have hx0 : 0 < min ξ (1 / 20) := lt_min hξ0 (by norm_num)
    have ha1 : min α (1 / 20) ≤ 1 / 20 := min_le_right _ _
    have hx1 : min ξ (1 / 20) ≤ 1 / 20 := min_le_right _ _
    refine ⟨NOf (min α (1 / 20)) (min ξ (1 / 20)) k,
      main_arith C0 _ α ξ k hα0 hα2 hξ0 hξ1 hk (hC0 _ _ ha0 ha1 hx0 hx1 k hk), ?_⟩
    refine ⟨Seed (mkPrm (min α (1 / 20)) (min ξ (1 / 20)) k), inferInstance,
      seedMeas (mkPrm (min α (1 / 20)) (min ξ (1 / 20)) k), main_seed_isProb _, ?_⟩
    intro X _
    refine ⟨mech (mkPrm (min α (1 / 20)) (min ξ (1 / 20)) k), ?_, ?_⟩
    · intro P A s
      exact seed_measurableSet _ _ _
    · intro P A
      exact le_trans (main_fail _ _ k ha0 ha1 hx0 hx1 hk P A α (min_le_left _ _))
        (ENNReal.ofReal_le_ofReal (min_le_left _ _))
end HADA

open MeasureTheory IsRandomnessNecessaryADA.Plain HierADA
theorem solution :
    ∃ C : ℝ, ∀ α ξ : ℝ, 0 < α → α < 1 → 0 < ξ → ξ < 1 → ∀ k : ℕ,
      ∃ N : ℕ, (N : ℝ) ≤ C * (Real.sqrt k / α + 1 / α ^ 2) * Real.log (k / (α * ξ)) ^ 5 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
        ∀ (X : Type) [Fintype X], ∃ M : RandMechanism Ω X N,
          (∀ (P : PMF X) (A : Analyst X) (s : Fin N → X),
            MeasurableSet {ω | interaction (M ω) A s k ∈ errorEvent P α}) ∧
          ∀ (P : PMF X) (A : Analyst X), failureProb μ M P A α k ≤ ENNReal.ofReal ξ := HADA.main_3_8
