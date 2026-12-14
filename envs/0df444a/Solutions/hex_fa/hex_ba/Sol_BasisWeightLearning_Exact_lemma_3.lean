-- Prove2me | solution 1 for BasisWeightLearning.Exact.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:48:48.269101+00:00
-- url     : https://prove2.me/submissions/ae986fed-ecd4-48ce-add6-acbce4a97f14

import Definitions.hex_9a.hex_04.Def_BasisWeightLearning_Exact_Basis
import Definitions.hex_41.hex_09.Def_BasisWeightLearning_Exact_VectorFrontier

open BasisWeightLearning.Exact

namespace P2M_fabab9fa

open MeasureTheory Filter Topology

instance instFin : IsFiniteMeasure intervalMeasure := by
  show IsFiniteMeasure (volume : Measure unitInterval)
  infer_instance

lemma sum_smul_toLp_ae {m : ℕ} (s : Finset (Fin m)) (c : Fin m → ℝ) (f : Fin m → ValueFunction)
    (hf : ∀ i, MemLp (f i) 2 intervalMeasure) :
    (⇑(∑ i ∈ s, c i • (hf i).toLp (f i)) : Theta → ℝ) =ᵐ[intervalMeasure]
      fun θ => ∑ i ∈ s, c i * f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • (hf a).toLp (f a)) (∑ i ∈ s, c i • (hf i).toLp (f i)),
      Lp.coeFn_smul (c a) ((hf a).toLp (f a)), (hf a).coeFn_toLp, ih] with θ h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert ha, smul_eq_mul]

variable {d : ℕ}

lemma memLp_evaluate (Φ : BasisFamily d) (v : Fin (d + 1) → ℝ) :
    MemLp (Φ.evaluate v) 2 intervalMeasure := by
  have : Φ.evaluate v = fun θ => ∑ i, v i * Φ.function i θ := rfl
  rw [this]
  exact memLp_finsetSum _ (fun i _ => (Φ.squareIntegrable i).const_mul (v i))

lemma eval_ae_zero (Φ : BasisFamily d) (v : Fin (d + 1) → ℝ)
    (h : Φ.evaluate v =ᵐ[intervalMeasure] 0) : v = 0 := by
  have hind := Φ.independent
  rw [Fintype.linearIndependent_iff] at hind
  have hsum : ∑ i, v i • (Φ.squareIntegrable i).toLp (Φ.function i) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [sum_smul_toLp_ae Finset.univ v Φ.function Φ.squareIntegrable, h]
      with θ h1 h2
    rw [h1]
    exact h2
  funext i
  exact hind v hsum i

lemma evaluate_injective (Φ : BasisFamily d) : Function.Injective Φ.evaluate := by
  intro y y' h
  have : y - y' = 0 := by
    apply eval_ae_zero Φ
    refine Filter.Eventually.of_forall (fun θ => ?_)
    have h' := congrFun h θ
    simp only [BasisFamily.evaluate, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.zero_apply] at h' ⊢
    rw [h', sub_self]
  exact sub_eq_zero.1 this

lemma integral_mul_evaluate (Φ : BasisFamily d) (π : ValueFunction)
    (hπ : MemLp π 2 intervalMeasure) (y : Fin (d + 1) → ℝ) :
    ∫ θ, π θ * Φ.evaluate y θ ∂intervalMeasure =
      ∑ i, y i * ∫ θ, π θ * Φ.function i θ ∂intervalMeasure := by
  have hint : ∀ i, Integrable (fun θ => π θ * Φ.function i θ) intervalMeasure :=
    fun i => hπ.integrable_mul (Φ.squareIntegrable i)
  have hpt : ∀ θ, π θ * Φ.evaluate y θ = ∑ i, y i * (π θ * Φ.function i θ) := by
    intro θ
    simp only [BasisFamily.evaluate, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun i _ => (hint i).const_mul (y i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul]

/-- Gram nondegeneracy. -/
lemma gram_nondeg (Φ : BasisFamily d) (v : Fin (d + 1) → ℝ) (hv : v ≠ 0) :
    ∃ j, ∑ i, v i * ∫ θ, Φ.function j θ * Φ.function i θ ∂intervalMeasure ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hev := memLp_evaluate Φ v
  -- ∫ (eval v)^2 = ∑ i, v i * ∫ eval v * φ_i = ∑ i, v i * (∑ i', v i' * G i i') = 0
  have h1 : ∫ θ, Φ.evaluate v θ * Φ.evaluate v θ ∂intervalMeasure = 0 := by
    rw [integral_mul_evaluate Φ _ hev v]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h2 : ∫ θ, Φ.evaluate v θ * Φ.function i θ ∂intervalMeasure =
        ∫ θ, Φ.function i θ * Φ.evaluate v θ ∂intervalMeasure := by
      congr 1; funext θ; ring
    rw [h2, integral_mul_evaluate Φ _ (Φ.squareIntegrable i) v, hcon i, mul_zero]
  have hnn : (0 : ValueFunction) ≤ fun θ => Φ.evaluate v θ * Φ.evaluate v θ :=
    fun θ => mul_self_nonneg _
  have hintg : Integrable (fun θ => Φ.evaluate v θ * Φ.evaluate v θ) intervalMeasure :=
    hev.integrable_mul hev
  have hae := (integral_eq_zero_iff_of_nonneg hnn hintg).1 h1
  have hae' : Φ.evaluate v =ᵐ[intervalMeasure] 0 := by
    filter_upwards [hae] with θ hθ
    simpa using hθ
  exact hv (eval_ae_zero Φ v hae')

lemma vf_of_unique_max {n : ℕ} (W : Set (Fin (n + 1) → ℝ)) (c : Fin (n + 1) → ℝ)
    (hc : ∀ i, 0 ≤ c i) (x : Fin (n + 1) → ℝ) (hx : x ∈ W)
    (hmax : ∀ y ∈ W, y ≠ x → ∑ i, y i * c i < ∑ i, x i * c i) : x ∈ vectorFrontier W := by
  refine ⟨hx, ?_⟩
  by_cases hs : ∑ i, c i = 0
  · have hc0 : ∀ i, c i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hc i)).1 hs i (Finset.mem_univ i)
    refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro i; dsimp only; split_ifs <;> norm_num
    · simp
    · intro y hy hne
      have := hmax y hy hne
      simp [hc0] at this
  · have hpos : 0 < ∑ i, c i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hc i) (Ne.symm hs)
    refine ⟨fun i => c i / ∑ j, c j, ?_, ?_, ?_⟩
    · intro i; exact div_nonneg (hc i) hpos.le
    · rw [← Finset.sum_div, div_self hs]
    · intro y hy hne
      have := hmax y hy hne
      have e1 : ∀ z : Fin (n + 1) → ℝ,
          ∑ i, (c i / ∑ j, c j) * z i = (∑ i, z i * c i) / ∑ j, c j := by
        intro z
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      show ∑ i, (c i / ∑ j, c j) * y i < ∑ i, (c i / ∑ j, c j) * x i
      rw [e1, e1]
      exact div_lt_div_of_pos_right this hpos

lemma exists_good_s {m : ℕ} (W : Set (Fin m → ℝ)) (hW : W.Finite)
    (g : (Fin m → ℝ) → Fin m → ℝ) (hg : ∀ v, v ≠ 0 → ∃ j, g v j ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      ∑ j : Fin m, s ^ (j : ℕ) * g (y - y') j ≠ 0 := by
  classical
  let P : (Fin m → ℝ) → Polynomial ℝ := fun v =>
    ∑ j : Fin m, Polynomial.C (g v j) * Polynomial.X ^ (j : ℕ)
  have hPeval : ∀ v s, (P v).eval s = ∑ j : Fin m, s ^ (j : ℕ) * g v j := by
    intro v s
    simp only [P]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hPne : ∀ v, v ≠ 0 → P v ≠ 0 := by
    intro v hv hP
    obtain ⟨j₀, hj₀⟩ := hg v hv
    have := congrArg (fun p => Polynomial.coeff p (j₀ : ℕ)) hP
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_ite_eq] at this
    simp only [Finset.mem_univ, if_true] at this
    exact hj₀ this
  let B : Set ℝ := ⋃ p ∈ W ×ˢ W, {s | p.1 ≠ p.2 ∧ (P (p.1 - p.2)).eval s = 0}
  have hB : B.Finite := by
    apply Set.Finite.biUnion (hW.prod hW)
    intro p _
    by_cases h : p.1 = p.2
    · simp [h]
    · apply (Polynomial.finite_setOfPred_isRoot (hPne _ (sub_ne_zero.2 h))).subset
      intro s hs
      exact hs.2
  obtain ⟨s, hs0, hsB⟩ := (Set.Ioi_infinite (0:ℝ)).exists_notMem_finite hB
  refine ⟨s, hs0, fun y hy y' hy' hne h0 => ?_⟩
  apply hsB
  simp only [B, Set.mem_iUnion]
  exact ⟨(y, y'), ⟨hy, hy'⟩, hne, by rw [hPeval]; exact h0⟩

end P2M_fabab9fa

open MeasureTheory Filter Topology

open P2M_fabab9fa in
theorem solution (d : ℕ) (Φ : BasisFamily d)
    (W : Set (Fin (d + 1) → ℝ)) (hW : W.Finite) :
    (∀ u ∈ functionFrontier (Φ.evaluate '' W),
      ∃ w ∈ vectorFrontier W, Φ.evaluate w = u) ∧
    functionFrontier (Φ.evaluate '' W) =
      functionFrontier (Φ.evaluate '' vectorFrontier W) := by
  have hcoef_nonneg : ∀ π : ValueFunction, (∀ θ, 0 ≤ π θ) →
      ∀ i, 0 ≤ ∫ θ, π θ * Φ.function i θ ∂intervalMeasure :=
    fun π hπ i => MeasureTheory.integral_nonneg (fun θ => mul_nonneg (hπ θ) (Φ.nonnegative i θ))
  have hVFsub : vectorFrontier W ⊆ W := fun z hz => hz.1
  have part1 : ∀ u ∈ functionFrontier (Φ.evaluate '' W),
      ∃ w ∈ vectorFrontier W, Φ.evaluate w = u := by
    rintro u ⟨⟨w, hwW, rfl⟩, π, ⟨hπL2, hπnn, _⟩, hπexp⟩
    refine ⟨w, ?_, rfl⟩
    apply vf_of_unique_max W (fun i => ∫ θ, π θ * Φ.function i θ ∂intervalMeasure)
      (hcoef_nonneg π hπnn) w hwW
    intro y hy hne
    have hne' : Φ.evaluate y ≠ Φ.evaluate w := fun h => hne (evaluate_injective Φ h)
    have := hπexp (Φ.evaluate y) ⟨y, hy, rfl⟩ hne'
    rwa [integral_mul_evaluate Φ π hπL2, integral_mul_evaluate Φ π hπL2] at this
  refine ⟨part1, ?_⟩
  ext u
  constructor
  · intro hu
    obtain ⟨w, hwVF, rfl⟩ := part1 u hu
    obtain ⟨_, π, hπ, hπexp⟩ := hu
    refine ⟨⟨w, hwVF, rfl⟩, π, hπ, ?_⟩
    rintro v ⟨y, hy, rfl⟩ hne
    exact hπexp _ ⟨y, hVFsub hy, rfl⟩ hne
  · rintro ⟨⟨w, hwVF, rfl⟩, π0, ⟨hπ0L2, hπ0nn, hπ01⟩, hπ0exp⟩
    have hwW : w ∈ W := hVFsub hwVF
    refine ⟨⟨w, hwW, rfl⟩, ?_⟩
    -- coefficients of π0
    set c0 : Fin (d + 1) → ℝ := fun i => ∫ θ, π0 θ * Φ.function i θ ∂intervalMeasure with hc0
    have hc0nn : ∀ i, 0 ≤ c0 i := hcoef_nonneg π0 hπ0nn
    set I0 : (Fin (d + 1) → ℝ) → ℝ := fun y => ∑ i, y i * c0 i with hI0
    have hI0int : ∀ y, ∫ θ, π0 θ * Φ.evaluate y θ ∂intervalMeasure = I0 y :=
      fun y => integral_mul_evaluate Φ π0 hπ0L2 y
    have hI0exp : ∀ y ∈ vectorFrontier W, y ≠ w → I0 y < I0 w := by
      intro y hy hne
      have hne' : Φ.evaluate y ≠ Φ.evaluate w := fun h => hne (evaluate_injective Φ h)
      have := hπ0exp (Φ.evaluate y) ⟨y, hy, rfl⟩ hne'
      rwa [hI0int, hI0int] at this
    -- choice of s
    set gv : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun v j =>
      ∑ i, v i * ∫ θ, Φ.function j θ * Φ.function i θ ∂intervalMeasure with hgv
    obtain ⟨s, hs0, hsgood⟩ := exists_good_s W hW gv (fun v hv => gram_nondeg Φ v hv)
    set tvec : Fin (d + 1) → ℝ := fun j => s ^ (j : ℕ) with htvec
    set h : ValueFunction := Φ.evaluate tvec with hhdef
    have hhL2 : MemLp h 2 intervalMeasure := memLp_evaluate Φ tvec
    have hhnn : ∀ θ, 0 ≤ h θ := fun θ =>
      Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hs0.le _) (Φ.nonnegative j θ))
    set k : Fin (d + 1) → ℝ := fun i => ∫ θ, h θ * Φ.function i θ ∂intervalMeasure with hk
    have hknn : ∀ i, 0 ≤ k i := hcoef_nonneg h hhnn
    set J : (Fin (d + 1) → ℝ) → ℝ := fun y => ∑ i, y i * k i with hJ
    have hJv : ∀ v, J v = ∑ j : Fin (d + 1), s ^ (j : ℕ) * gv v j := by
      intro v
      have e1 : J v = ∫ θ, h θ * Φ.evaluate v θ ∂intervalMeasure :=
        (integral_mul_evaluate Φ h hhL2 v).symm
      have e2 : ∫ θ, h θ * Φ.evaluate v θ ∂intervalMeasure =
          ∫ θ, Φ.evaluate v θ * Φ.evaluate tvec θ ∂intervalMeasure := by
        congr 1; funext θ; rw [hhdef]; ring
      rw [e1, e2, integral_mul_evaluate Φ _ (memLp_evaluate Φ v) tvec]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have e3 : ∫ θ, Φ.evaluate v θ * Φ.function j θ ∂intervalMeasure =
          ∫ θ, Φ.function j θ * Φ.evaluate v θ ∂intervalMeasure := by
        congr 1; funext θ; ring
      rw [e3, integral_mul_evaluate Φ _ (Φ.squareIntegrable j) v]
    have hJinj : ∀ y ∈ W, ∀ y' ∈ W, J y = J y' → y = y' := by
      intro y hy y' hy' hJeq
      by_contra hne
      apply hsgood y hy y' hy' hne
      rw [← hJv]
      have : J (y - y') = J y - J y' := by
        simp only [hJ, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [this, hJeq, sub_self]
    -- choice of ε
    have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ W, ∀ y' ∈ W, I0 y < I0 y' →
        I0 y + ε * J y < I0 y' + ε * J y' := by
      have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ W ×ˢ W, I0 p.1 < I0 p.2 →
          I0 p.1 + ε * J p.1 < I0 p.2 + ε * J p.2 := by
        rw [Filter.eventually_all_finite (hW.prod hW)]
        intro p _
        by_cases hlt : I0 p.1 < I0 p.2
        · have h1 : Tendsto (fun ε : ℝ => I0 p.1 + ε * J p.1) (𝓝[>] 0) (𝓝 (I0 p.1)) := by
            have hc : Continuous (fun ε : ℝ => I0 p.1 + ε * J p.1) := by fun_prop
            have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
            simpa using this
          have h2 : Tendsto (fun ε : ℝ => I0 p.2 + ε * J p.2) (𝓝[>] 0) (𝓝 (I0 p.2)) := by
            have hc : Continuous (fun ε : ℝ => I0 p.2 + ε * J p.2) := by fun_prop
            have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
            simpa using this
          filter_upwards [h1.eventually_lt h2 hlt] with ε hε _ using hε
        · exact Filter.Eventually.of_forall (fun ε h => absurd h hlt)
      obtain ⟨ε, hε1, hε2⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨ε, hε2, fun y hy y' hy' hlt => hε1 (y, y') ⟨hy, hy'⟩ hlt⟩
    obtain ⟨ε, hεpos, hεsmall⟩ := hε
    set L : (Fin (d + 1) → ℝ) → ℝ := fun y => I0 y + ε * J y with hL
    have hLsum : ∀ y, ∑ i, y i * (c0 i + ε * k i) = L y := by
      intro y
      simp only [hL, hI0, hJ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    obtain ⟨x, hxW, hxmax⟩ := Set.exists_max_image W L hW ⟨w, hwW⟩
    have huniq : ∀ y ∈ W, y ≠ x → L y < L x := by
      intro y hy hne
      rcases lt_or_eq_of_le (hxmax y hy) with hlt | heq
      · exact hlt
      · exfalso
        have hI : I0 y = I0 x := by
          rcases lt_trichotomy (I0 y) (I0 x) with h1 | h1 | h1
          · exact absurd heq (ne_of_lt (hεsmall y hy x hxW h1))
          · exact h1
          · exact absurd heq.symm (ne_of_lt (hεsmall x hxW y hy h1))
        have hJeq : J y = J x := by
          have : ε * J y = ε * J x := by simp only [hL] at heq; linarith
          exact mul_left_cancel₀ hεpos.ne' this
        exact hne (hJinj y hy x hxW hJeq)
    have hxVF : x ∈ vectorFrontier W := by
      apply vf_of_unique_max W (fun i => c0 i + ε * k i)
        (fun i => add_nonneg (hc0nn i) (mul_nonneg hεpos.le (hknn i))) x hxW
      intro y hy hne
      rw [hLsum, hLsum]
      exact huniq y hy hne
    have hxw : x = w := by
      by_contra hne
      have h1 : I0 x < I0 w := hI0exp x hxVF hne
      have h2 := hεsmall x hxW w hwW h1
      have h3 := hxmax w hwW
      simp only [hL] at h3
      linarith
    have hwmax : ∀ y ∈ W, y ≠ w → L y < L w := by
      intro y hy hne
      rw [← hxw] at hne ⊢
      exact huniq y hy hne
    -- the perturbed density
    have hπ0int : Integrable π0 intervalMeasure := hπ0L2.integrable one_le_two
    have hhint : Integrable h intervalMeasure := hhL2.integrable one_le_two
    set Z : ℝ := 1 + ε * ∫ θ, h θ ∂intervalMeasure with hZ
    have hZpos : 0 < Z := by
      have hint0 : 0 ≤ ∫ θ, h θ ∂intervalMeasure := MeasureTheory.integral_nonneg hhnn
      have : 0 ≤ ε * ∫ θ, h θ ∂intervalMeasure := mul_nonneg hεpos.le hint0
      linarith
    set π : ValueFunction := fun θ => Z⁻¹ * (π0 θ + ε * h θ) with hπdef
    have hπL2 : MemLp π 2 intervalMeasure :=
      (hπ0L2.add (hhL2.const_mul ε)).const_mul Z⁻¹
    refine ⟨π, ⟨hπL2, ?_, ?_⟩, ?_⟩
    · intro θ
      exact mul_nonneg (inv_nonneg.2 hZpos.le)
        (add_nonneg (hπ0nn θ) (mul_nonneg hεpos.le (hhnn θ)))
    · show ∫ θ, Z⁻¹ * (π0 θ + ε * h θ) ∂intervalMeasure = 1
      rw [integral_const_mul, integral_add hπ0int (hhint.const_mul ε), integral_const_mul, hπ01]
      exact inv_mul_cancel₀ hZpos.ne'
    · rintro v ⟨y, hy, rfl⟩ hne
      have hyw : y ≠ w := fun hyw => hne (hyw ▸ rfl)
      have hci : ∀ i, ∫ θ, π θ * Φ.function i θ ∂intervalMeasure = Z⁻¹ * (c0 i + ε * k i) := by
        intro i
        have hpt : ∀ θ, π θ * Φ.function i θ =
            Z⁻¹ * (π0 θ * Φ.function i θ + ε * (h θ * Φ.function i θ)) := fun θ => by
          simp only [hπdef]; ring
        simp_rw [hpt]
        have hi1 : Integrable (fun θ => π0 θ * Φ.function i θ) intervalMeasure :=
          hπ0L2.integrable_mul (Φ.squareIntegrable i)
        have hi2 : Integrable (fun θ => ε * (h θ * Φ.function i θ)) intervalMeasure :=
          (hhL2.integrable_mul (Φ.squareIntegrable i)).const_mul ε
        rw [integral_const_mul, integral_add hi1 hi2, integral_const_mul]
      have hval : ∀ y, ∫ θ, π θ * Φ.evaluate y θ ∂intervalMeasure = Z⁻¹ * L y := by
        intro y
        rw [integral_mul_evaluate Φ π hπL2 y]
        simp_rw [hci]
        rw [← hLsum y, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hval, hval]
      exact mul_lt_mul_of_pos_left (hwmax y hy hyw) (inv_pos.2 hZpos)
