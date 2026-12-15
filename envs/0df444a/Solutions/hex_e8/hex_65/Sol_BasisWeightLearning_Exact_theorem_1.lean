-- Prove2me | solution 1 for BasisWeightLearning.Exact.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:06:33.724917+00:00
-- url     : https://prove2.me/submissions/57b335fc-aa7f-4b28-94d4-44e1b4104ba8

import Definitions.hex_10.hex_ae.Def_BasisWeightLearning_Exact_FunctionRecursion
import Definitions.hex_2a.hex_d4.Def_BasisWeightLearning_Exact_WeightRecursion
import Definitions.hex_a4.hex_b9.Def_BasisWeightLearning_Exact_Policy
open scoped BigOperators
open MeasureTheory Polynomial
open BasisWeightLearning.Exact

namespace BWLAux

lemma iv_univ : intervalMeasure Set.univ = 1 := by
  unfold intervalMeasure
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  rw [Set.image_univ, Subtype.range_coe]; simp [Real.volume_Icc]

instance : IsFiniteMeasure intervalMeasure := ⟨by rw [iv_univ]; simp⟩

lemma eval_cont (w : Weight) : Continuous (evaluate w) := by
  unfold evaluate; fun_prop

lemma eval_bdd (w : Weight) : ∃ C, ∀ θ, ‖evaluate w θ‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image (eval_cont w).norm).bddAbove
  exact ⟨C, fun θ => hC ⟨θ, trivial, rfl⟩⟩

lemma int_mul {ψ : ValueFunction} (hψ : MemLp ψ 2 intervalMeasure) (w : Weight) :
    Integrable (fun θ => ψ θ * evaluate w θ) intervalMeasure := by
  obtain ⟨C, hC⟩ := eval_bdd w
  exact (hψ.integrable (by norm_num)).mul_bdd (eval_cont w).aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

lemma eval_inj : Function.Injective evaluate := by
  intro p q h
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.Icc (0:ℝ) 1)
  · intro x hx
    have := congrFun h ⟨x, hx⟩
    simpa [evaluate] using this
  · exact Set.Icc_infinite (by norm_num)

lemma integral_iv (g : ℝ → ℝ) :
    ∫ θ : Theta, g θ ∂intervalMeasure = ∫ x in Set.Icc (0:ℝ) 1, g x :=
  integral_subtype_comap measurableSet_Icc g


noncomputable def antider (w : Weight) : Weight :=
  ∑ i ∈ Finset.range (w.natDegree + 1), C (w.coeff i / (i + 1)) * X ^ (i + 1)

lemma deriv_antider (w : Weight) : derivative (antider w) = w := by
  unfold antider
  rw [derivative_sum]
  conv_rhs => rw [w.as_sum_range_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow]
  congr 2
  · push_cast; field_simp
  
lemma eval_antider_zero (w : Weight) : (antider w).eval 0 = 0 := by
  simp [antider, eval_finsetSum]

lemma antider_inj : Function.Injective antider := by
  intro a b h
  rw [← deriv_antider a, ← deriv_antider b, h]

noncomputable def qt (t : ℝ) : ValueFunction := fun θ => if (θ : ℝ) ≤ t then t⁻¹ else 0

lemma qt_formula (t : ℝ) (ht1 : t ≤ 1) (ht0 : 0 < t) (w : Weight) :
    ∫ θ, qt t θ * evaluate w θ ∂intervalMeasure = t⁻¹ * (antider w).eval t := by
  have h1 : ∫ θ, qt t θ * evaluate w θ ∂intervalMeasure =
      ∫ x in Set.Icc (0:ℝ) 1, (Set.Iic t).indicator (fun x => t⁻¹ * w.eval x) x := by
    rw [← integral_iv]
    congr 1; ext θ
    simp only [qt, evaluate, Set.indicator, Set.mem_Iic]
    split_ifs <;> simp
  rw [h1, setIntegral_indicator measurableSet_Iic]
  have h2 : Set.Icc (0:ℝ) 1 ∩ Set.Iic t = Set.Icc 0 t := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]; constructor
    · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨a, c.trans ht1⟩, c⟩
  rw [h2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht0.le,
    intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => (antider w).eval x)]
  · rw [eval_antider_zero, sub_zero]
  · intro x _
    have := (antider w).hasDerivAt x
    rwa [deriv_antider] at this
  · exact (w.continuous).intervalIntegrable _ _

lemma qt_density (t : ℝ) (ht1 : t ≤ 1) (ht0 : 0 < t) : IsDensity (qt t) := by
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable (qt t) := by
      unfold qt
      exact Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
        measurable_const measurable_const
    refine MemLp.of_bound hm.aestronglyMeasurable t⁻¹ (Filter.Eventually.of_forall ?_)
    intro θ; unfold qt; split_ifs <;> simp [abs_of_pos ht0, ht0.le]
  · intro θ; unfold qt; split_ifs <;> positivity
  · have := qt_formula t ht1 ht0 1
    simp only [evaluate, eval_one, mul_one] at this
    rw [this]
    simp [antider]
    exact inv_mul_cancel₀ ht0.ne'


noncomputable def phi (ψ u : ValueFunction) : ℝ := ∫ θ, ψ θ * u θ ∂intervalMeasure

def IsPolyF (u : ValueFunction) : Prop := ∃ w : Weight, evaluate w = u

lemma int_mul' {ψ u : ValueFunction} (hψ : MemLp ψ 2 intervalMeasure) (hu : IsPolyF u) :
    Integrable (fun θ => ψ θ * u θ) intervalMeasure := by
  obtain ⟨w, rfl⟩ := hu; exact int_mul hψ w

lemma phi_mix {ψ q u : ValueFunction} (hψ : MemLp ψ 2 intervalMeasure)
    (hq : MemLp q 2 intervalMeasure) (hu : IsPolyF u) (N ε : ℝ) :
    phi (fun θ => N * (ψ θ + ε * q θ)) u = N * (phi ψ u + ε * phi q u) := by
  unfold phi
  have h1 := int_mul' hψ hu
  have h2 := (int_mul' hq hu).const_mul ε
  rw [← integral_const_mul ε, ← integral_add h1 h2, ← integral_const_mul N]
  congr 1; ext θ; ring

lemma Sep (Z : Finset ValueFunction) (hZ : ∀ u ∈ Z, IsPolyF u) :
    ∃ q, IsDensity q ∧ Set.InjOn (phi q) (Z : Set ValueFunction) := by
  classical
  set W := Z.preimage evaluate eval_inj.injOn
  set R : Finset ℝ := (W ×ˢ W).biUnion (fun p => (antider p.1 - antider p.2).roots.toFinset)
  obtain ⟨t, ⟨ht0, ht1⟩, htR⟩ := (Set.Ioc_infinite (by norm_num : (0:ℝ) < 1)).exists_notMem_finset R
  refine ⟨qt t, qt_density t ht1 ht0, ?_⟩
  intro u1 hu1 u2 hu2 h
  obtain ⟨w1, rfl⟩ := hZ u1 hu1
  obtain ⟨w2, rfl⟩ := hZ u2 hu2
  unfold phi at h
  rw [qt_formula t ht1 ht0, qt_formula t ht1 ht0] at h
  have h' : (antider w1).eval t = (antider w2).eval t :=
    mul_left_cancel₀ (inv_ne_zero ht0.ne') h
  by_contra hne
  have hw : w1 ≠ w2 := fun e => hne (e ▸ rfl)
  have hd : antider w1 - antider w2 ≠ 0 := sub_ne_zero.2 (fun e => hw (antider_inj e))
  apply htR
  simp only [R, Finset.mem_biUnion, Finset.mem_product, Multiset.mem_toFinset]
  refine ⟨(w1, w2), ⟨?_, ?_⟩, ?_⟩
  · simpa [W] using hu1
  · simpa [W] using hu2
  · rw [mem_roots hd]; simp [IsRoot, h']

lemma Core (Z : Finset ValueFunction) (hZ : ∀ u ∈ Z, IsPolyF u) (hne : Z.Nonempty)
    (q : ValueFunction) (hq : IsDensity q) (hinj : Set.InjOn (phi q) (Z : Set ValueFunction))
    (ψ : ValueFunction) (hψ : MemLp ψ 2 intervalMeasure) (hψ0 : ∀ θ, 0 ≤ ψ θ) :
    ∃ v ∈ Z, (∀ c ∈ Z, phi ψ c ≤ phi ψ v) ∧ v ∈ functionFrontier (Z : Set ValueFunction) := by
  classical
  set M := Z.filter (fun c => ∀ c' ∈ Z, phi ψ c' ≤ phi ψ c) with hMdef
  have hMne : M.Nonempty := by
    obtain ⟨m, hm, hmax⟩ := Z.exists_max_image (phi ψ) hne
    exact ⟨m, Finset.mem_filter.2 ⟨hm, hmax⟩⟩
  obtain ⟨v, hvM, hvmax⟩ := M.exists_max_image (phi q) hMne
  have hvZ : v ∈ Z := (Finset.mem_filter.1 hvM).1
  have hvψ : ∀ c ∈ Z, phi ψ c ≤ phi ψ v := (Finset.mem_filter.1 hvM).2
  have hev : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ c ∈ Z, c ≠ v →
      phi ψ c + ε * phi q c < phi ψ v + ε * phi q v := by
    rw [Filter.eventually_all_finset]
    intro c hc
    by_cases hcM : c ∈ M
    · have h1 : phi ψ c = phi ψ v :=
        le_antisymm (hvψ c hc) ((Finset.mem_filter.1 hcM).2 v hvZ)
      filter_upwards [self_mem_nhdsWithin] with ε hε hne'
      have h2 : phi q c < phi q v := lt_of_le_of_ne (hvmax c hcM)
        (fun h => hne' (hinj hc hvZ h))
      have : (0:ℝ) < ε := hε
      nlinarith
    · have hlt : phi ψ c < phi ψ v := by
        by_contra hcon
        push Not at hcon
        exact hcM (Finset.mem_filter.2 ⟨hc, fun c' hc' => (hvψ c' hc').trans hcon⟩)
      have hcont : Filter.Tendsto (fun ε : ℝ => (phi ψ v + ε * phi q v) - (phi ψ c + ε * phi q c))
          (nhds 0) (nhds ((phi ψ v + 0 * phi q v) - (phi ψ c + 0 * phi q c))) := by
        apply Continuous.tendsto; fun_prop
      have hpos : (0:ℝ) < (phi ψ v + 0 * phi q v) - (phi ψ c + 0 * phi q c) := by
        simp; linarith
      have := (hcont.eventually (lt_mem_nhds hpos))
      filter_upwards [nhdsWithin_le_nhds this] with ε hε _
      linarith
  obtain ⟨ε, hε, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hεpos' : (0:ℝ) < ε := hεpos
  refine ⟨v, hvZ, hvψ, hvZ, ?_⟩
  obtain ⟨hqL, hq0, hq1⟩ := hq
  set π' : ValueFunction := fun θ => ψ θ + ε * q θ
  have hπ'L : MemLp π' 2 intervalMeasure := hψ.add (hqL.const_mul ε)
  have hint : ∫ θ, π' θ ∂intervalMeasure = ∫ θ, ψ θ ∂intervalMeasure + ε := by
    simp only [π']
    rw [integral_add (hψ.integrable (by norm_num)) ((hqL.integrable (by norm_num)).const_mul ε),
      integral_const_mul, hq1, mul_one]
  have hNpos : 0 < ∫ θ, π' θ ∂intervalMeasure := by
    rw [hint]
    have : 0 ≤ ∫ θ, ψ θ ∂intervalMeasure := integral_nonneg (fun θ => hψ0 θ)
    linarith
  set N := ∫ θ, π' θ ∂intervalMeasure
  refine ⟨fun θ => N⁻¹ * (ψ θ + ε * q θ), ⟨hπ'L.const_mul N⁻¹, ?_, ?_⟩, ?_⟩
  · intro θ
    have := hq0 θ; have := hψ0 θ
    positivity
  · rw [integral_const_mul]; exact inv_mul_cancel₀ hNpos.ne'
  · intro c hc hcv
    have e1 := phi_mix hψ hqL (hZ c hc) N⁻¹ ε
    have e2 := phi_mix hψ hqL (hZ v hvZ) N⁻¹ ε
    unfold phi at e1 e2
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left (hε c hc hcv) (inv_pos.2 hNpos)


def NN (ψ : ValueFunction) : Prop := MemLp ψ 2 intervalMeasure ∧ ∀ θ, 0 ≤ ψ θ

lemma IsDensity.nn {π : ValueFunction} (h : IsDensity π) : NN π := ⟨h.1, h.2.1⟩

lemma CoreS (Z : Set ValueFunction) (hZf : Z.Finite) (hZ : ∀ u ∈ Z, IsPolyF u) (hne : Z.Nonempty)
    (ψ : ValueFunction) (hψ : NN ψ) :
    ∃ v ∈ Z, (∀ c ∈ Z, phi ψ c ≤ phi ψ v) ∧ v ∈ functionFrontier Z := by
  have hZ' : ∀ u ∈ hZf.toFinset, IsPolyF u := fun u hu => hZ u (by simpa using hu)
  obtain ⟨q, hq, hinj⟩ := Sep hZf.toFinset hZ'
  simp only [Set.Finite.coe_toFinset] at hinj
  obtain ⟨v, hv, h1, h2⟩ := Core hZf.toFinset hZ' (by simpa using hne) q hq (by simpa using hinj)
    ψ hψ.1 hψ.2
  simp only [Set.Finite.coe_toFinset, Set.Finite.mem_toFinset] at hv h1 h2
  exact ⟨v, hv, h1, h2⟩

lemma frontier_sub (Z : Set ValueFunction) : functionFrontier Z ⊆ Z := fun _ h => h.1

lemma dom (Z : Set ValueFunction) (hZf : Z.Finite) (hZ : ∀ u ∈ Z, IsPolyF u)
    {e : ValueFunction} (he : e ∈ Z) (ψ : ValueFunction) (hψ : NN ψ) :
    ∃ v ∈ functionFrontier Z, phi ψ e ≤ phi ψ v := by
  obtain ⟨v, _, h1, h2⟩ := CoreS Z hZf hZ ⟨e, he⟩ ψ hψ
  exact ⟨v, h2, h1 e he⟩

lemma frontier_restrict {X Y : Set ValueFunction} (hXY : X ⊆ Y) {u : ValueFunction}
    (hu : u ∈ X) (h : u ∈ functionFrontier Y) : u ∈ functionFrontier X := by
  obtain ⟨_, π, hπ, h⟩ := h
  exact ⟨hu, π, hπ, fun v hv hne => h v (hXY hv) hne⟩

lemma sandwich (Z X : Set ValueFunction) (hZf : Z.Finite) (hZ : ∀ u ∈ Z, IsPolyF u)
    (hXZ : X ⊆ Z) (hFX : functionFrontier Z ⊆ X) : functionFrontier X = functionFrontier Z := by
  apply Set.Subset.antisymm
  · intro u hu
    obtain ⟨huX, π, hπ, hstrict⟩ := hu
    obtain ⟨v, _, h1, h2⟩ := CoreS Z hZf hZ ⟨u, hXZ huX⟩ π (IsDensity.nn hπ)
    by_cases hvu : v = u
    · exact hvu ▸ h2
    · have := hstrict v (hFX h2) hvu
      have := h1 u (hXZ huX)
      unfold phi at this
      linarith
  · intro u hu
    exact frontier_restrict hXZ (hFX hu) hu

lemma phi_sum (π : ValueFunction) (hπ : MemLp π 2 intervalMeasure) (s : Finset ℕ)
    (p : ℕ → Weight) :
    phi π (evaluate (∑ i ∈ s, p i)) = ∑ i ∈ s, phi π (evaluate (p i)) := by
  unfold phi
  rw [← integral_finsetSum _ (fun i _ => int_mul hπ (p i))]
  congr 1; ext θ
  simp [evaluate, eval_finsetSum, Finset.mul_sum]

lemma phi_Cmul (π : ValueFunction) (c : ℝ) (p : Weight) :
    phi π (evaluate (C c * p)) = c * phi π (evaluate p) := by
  unfold phi
  rw [← integral_const_mul]
  congr 1; ext θ
  simp [evaluate]; ring


lemma wf_of_ff (W : Set Weight) (hW : W.Finite) {w : Weight} (hw : w ∈ W)
    (h : evaluate w ∈ functionFrontier (evaluate '' W)) : w ∈ weightFrontier W := by
  obtain ⟨_, π, hπ, hstrict⟩ := h
  set d := hW.toFinset.sup natDegree
  have hd : ∀ v ∈ W, v.natDegree ≤ d := fun v hv =>
    Finset.le_sup (f := natDegree) (by simpa using hv)
  set m : ℕ → ℝ := fun i => phi π (evaluate (X ^ i))
  have hm0 : ∀ i, 0 ≤ m i := by
    intro i
    simp only [m, phi, evaluate]
    apply integral_nonneg
    intro θ
    have := hπ.2.1 θ
    have : (0:ℝ) ≤ (θ:ℝ) := θ.2.1
    simp only [eval_pow, eval_X]
    positivity
  have hm00 : m 0 = 1 := by
    simp only [m, phi, evaluate, pow_zero, eval_one, mul_one]
    exact hπ.2.2
  set S := ∑ i : Fin (d+1), m i
  have hS : 1 ≤ S := by
    have := Finset.single_le_sum (f := fun i : Fin (d+1) => m i) (fun i _ => hm0 i)
      (Finset.mem_univ 0)
    simpa [hm00] using this
  have hSpos : 0 < S := by linarith
  have key : ∀ v ∈ W, ∑ i : Fin (d+1), m i / S * coordinates d v i =
      phi π (evaluate v) / S := by
    intro v hv
    have hv' : v.natDegree < d + 1 := Nat.lt_succ_of_le (hd v hv)
    conv_rhs => rw [as_sum_range' v (d+1) hv', phi_sum π hπ.1]
    simp only [coordinates]
    rw [Fin.sum_univ_eq_sum_range (fun i => m i / S * v.coeff i), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _; rw [← C_mul_X_pow_eq_monomial, phi_Cmul]; simp only [m]; ring
  refine ⟨hw, d, hd, ⟨w, hw, rfl⟩, fun i => m i / S, fun i => div_nonneg (hm0 i) hSpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div]; exact div_self hSpos.ne'
  · rintro y ⟨v, hv, rfl⟩ hne
    rw [key v hv, key w hw]
    apply div_lt_div_of_pos_right _ hSpos
    have hvw : evaluate v ≠ evaluate w := fun e => hne (by rw [eval_inj e])
    exact hstrict _ ⟨v, hv, rfl⟩ hvw


lemma phi_sumι {ι : Type} (π : ValueFunction) (hπ : MemLp π 2 intervalMeasure) (s : Finset ι)
    (p : ι → Weight) :
    phi π (evaluate (∑ i ∈ s, p i)) = ∑ i ∈ s, phi π (evaluate (p i)) := by
  unfold phi
  rw [← integral_finsetSum _ (fun i _ => int_mul hπ (p i))]
  congr 1; ext θ
  simp [evaluate, eval_finsetSum, Finset.mul_sum]

lemma phi_add (π : ValueFunction) (hπ : MemLp π 2 intervalMeasure) (p q : Weight) :
    phi π (evaluate (p + q)) = phi π (evaluate p) + phi π (evaluate q) := by
  unfold phi
  rw [← integral_add (int_mul hπ p) (int_mul hπ q)]
  congr 1; ext θ
  simp [evaluate]; ring

lemma phi_mulP (π : ValueFunction) (P N : Weight) :
    phi π (evaluate (P * N)) = phi (fun θ => π θ * evaluate P θ) (evaluate N) := by
  unfold phi
  congr 1; ext θ
  simp [evaluate]; ring

lemma nn_mul {π : ValueFunction} (hπ : NN π) (P : Weight) (hP : ∀ θ, 0 ≤ evaluate P θ) :
    NN (fun θ => π θ * evaluate P θ) := by
  refine ⟨?_, fun θ => mul_nonneg (hπ.2 θ) (hP θ)⟩
  obtain ⟨C, hC⟩ := eval_bdd P
  have h1 : MemLp (evaluate P) ⊤ intervalMeasure :=
    memLp_top_of_bound (eval_cont P).aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  exact MemLp.mul' (p := 2) (q := ⊤) h1 hπ.1

section Step
variable {A S : Type} [Fintype S]

noncomputable def candW (D : PolynomialData A S) (δ : ℝ) (W : Set Weight) (a : A) : Set Weight :=
  {w | ∃ next : S → Weight, (∀ s, next s ∈ W) ∧
    w = expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * next s}

lemma candW_mono (D : PolynomialData A S) (δ : ℝ) {V W : Set Weight} (h : V ⊆ W) (a : A) :
    candW D δ V a ⊆ candW D δ W a := by
  rintro w ⟨n, hn, rfl⟩; exact ⟨n, fun s => h (hn s), rfl⟩

lemma candW_finite (D : PolynomialData A S) (δ : ℝ) {W : Set Weight} (hW : W.Finite) (a : A) :
    (candW D δ W a).Finite := by
  have : candW D δ W a = (fun next : S → Weight =>
      expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * next s) ''
      (Set.univ.pi fun _ => W) := by
    ext w; simp [candW, eq_comm]
  rw [this]
  exact (Set.Finite.pi (fun _ => hW)).image _

lemma phi_cand (D : PolynomialData A S) (δ : ℝ) (a : A) (π : ValueFunction)
    (hπ : MemLp π 2 intervalMeasure) (next : S → Weight) :
    phi π (evaluate (expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * next s)) =
      phi π (evaluate (expectedWeight D a)) +
        δ * ∑ s, phi (fun θ => π θ * evaluate (D.probability a s) θ) (evaluate (next s)) := by
  rw [phi_add π hπ, phi_Cmul, phi_sumι π hπ]
  simp only [phi_mulP]

/-- Lemma A -/
lemma frontier_cand_sub (D : PolynomialData A S) (δ : ℝ) (hδ : 0 ≤ δ)
    (hP : ∀ a s θ, 0 ≤ evaluate (D.probability a s) θ)
    {V W : Set Weight} (hW : W.Finite) (hVW : V ⊆ W)
    (hV : evaluate '' V = functionFrontier (evaluate '' W)) (a : A) :
    functionFrontier (evaluate '' candW D δ W a) ⊆ evaluate '' candW D δ V a := by
  classical
  rintro c ⟨⟨cw, ⟨n, hn, rfl⟩, rfl⟩, π, hπ, hstrict⟩
  have hdom : ∀ s, ∃ m ∈ V, phi (fun θ => π θ * evaluate (D.probability a s) θ) (evaluate (n s)) ≤
      phi (fun θ => π θ * evaluate (D.probability a s) θ) (evaluate m) := by
    intro s
    obtain ⟨u, hu, hle⟩ := dom (evaluate '' W) (hW.image _) (fun u ⟨w, _, hw⟩ => ⟨w, hw⟩)
      ⟨n s, hn s, rfl⟩ _ (nn_mul (IsDensity.nn hπ) _ (hP a s))
    rw [← hV] at hu
    obtain ⟨m, hm, rfl⟩ := hu
    exact ⟨m, hm, hle⟩
  choose m hmV hmle using hdom
  have hc' : expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * m s ∈ candW D δ V a :=
    ⟨m, hmV, rfl⟩
  by_cases heq : evaluate (expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * m s) =
      evaluate (expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * n s)
  · exact ⟨_, hc', heq⟩
  · exfalso
    have h1 := hstrict _ ⟨_, candW_mono D δ hVW a hc', rfl⟩ heq
    have h2 := phi_cand D δ a π hπ.1 m
    have h3 := phi_cand D δ a π hπ.1 n
    have h1' : phi π (evaluate (expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * m s)) <
        phi π (evaluate (expectedWeight D a + Polynomial.C δ * ∑ s, D.probability a s * n s)) := h1
    rw [h2, h3] at h1'
    have : ∑ s, phi (fun θ => π θ * evaluate (D.probability a s) θ) (evaluate (n s)) ≤
        ∑ s, phi (fun θ => π θ * evaluate (D.probability a s) θ) (evaluate (m s)) :=
      Finset.sum_le_sum (fun s _ => hmle s)
    nlinarith

lemma polyIm (X : Set Weight) : ∀ u ∈ evaluate '' X, IsPolyF u := fun _ ⟨w, _, hw⟩ => ⟨w, hw⟩

lemma eval_candexpr (M : HiddenModel Theta A S) (D : PolynomialData A S) (hA1 : D.Represents M)
    (a : A) (n : S → Weight) :
    evaluate (expectedWeight D a + Polynomial.C M.discount * ∑ s, D.probability a s * n s) =
      fun θ => expectedReward M a θ + M.discount * ∑ s, M.probability a s θ * evaluate (n s) θ := by
  have hp : ∀ a s (θ : Theta), (D.probability a s).eval (θ:ℝ) = M.probability a s θ :=
    fun a s θ => congrFun (hA1.1 a s) θ
  have hr : ∀ a s (θ : Theta), (D.reward a s).eval (θ:ℝ) = M.reward a s θ :=
    fun a s θ => congrFun (hA1.2 a s) θ
  funext θ
  simp [evaluate, expectedWeight, expectedReward, eval_finsetSum, hp, hr]

lemma eval_cand (M : HiddenModel Theta A S) (D : PolynomialData A S) (hA1 : D.Represents M)
    (V : Set Weight) (a : A) :
    {u | ∃ next : S → ValueFunction, (∀ s, next s ∈ evaluate '' V) ∧
      u = fun θ => expectedReward M a θ + M.discount * ∑ s, M.probability a s θ * next s θ} =
    evaluate '' candW D M.discount V a := by
  ext u
  constructor
  · rintro ⟨next, hnext, rfl⟩
    choose n hnV hn using hnext
    refine ⟨_, ⟨n, hnV, rfl⟩, ?_⟩
    rw [eval_candexpr M D hA1]
    simp only [hn]
  · rintro ⟨_, ⟨n, hnV, rfl⟩, rfl⟩
    exact ⟨fun s => evaluate (n s), fun s => ⟨n s, hnV s, rfl⟩, eval_candexpr M D hA1 a n⟩

lemma step [Fintype A] (M : HiddenModel Theta A S) (hM : M.Valid) (D : PolynomialData A S)
    (hA1 : D.Represents M) (Wn : Set Weight) (hWf : Wn.Finite) (Un : Set ValueFunction)
    (hU : Un = functionFrontier (evaluate '' Wn)) :
    (weightFrontier (⋃ a, weightAction D M.discount Wn a)).Finite ∧
    functionFrontier (⋃ a, functionAction M Un a) =
      functionFrontier (evaluate '' weightFrontier (⋃ a, weightAction D M.discount Wn a)) := by
  classical
  set δ := M.discount
  have hδ : 0 ≤ δ := hM.1.le
  have hP : ∀ a s θ, 0 ≤ evaluate (D.probability a s) θ := by
    intro a s θ; rw [hA1.1 a s]; exact hM.2.2.1 a s θ
  set V := {w ∈ Wn | evaluate w ∈ Un}
  have hVW : V ⊆ Wn := fun w hw => hw.1
  have hV : evaluate '' V = functionFrontier (evaluate '' Wn) := by
    ext u; constructor
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩; rw [← hU]; exact hw
    · intro hu
      obtain ⟨w, hw, rfl⟩ := frontier_sub _ hu
      exact ⟨w, ⟨hw, by rw [hU]; exact hu⟩, rfl⟩
  have hUV : Un = evaluate '' V := by rw [hV, hU]
  have hact : ∀ a, functionAction M Un a = functionFrontier (evaluate '' candW D δ V a) := by
    intro a; unfold functionAction; rw [hUV, eval_cand M D hA1]
  set Y' : A → Set ValueFunction := fun a => evaluate '' candW D δ Wn a
  have hY'f : ∀ a, (Y' a).Finite := fun a => (candW_finite D δ hWf a).image _
  have hFY : ∀ a, functionFrontier (evaluate '' candW D δ V a) = functionFrontier (Y' a) := by
    intro a
    exact sandwich (Y' a) _ (hY'f a) (polyIm _) (Set.image_mono (candW_mono D δ hVW a))
      (frontier_cand_sub D δ hδ hP hWf hVW hV a)
  have hAsub : ∀ a, weightAction D δ Wn a ⊆ candW D δ Wn a := fun a w hw => hw.1
  have hAsup : ∀ a, functionFrontier (Y' a) ⊆ evaluate '' weightAction D δ Wn a := by
    intro a u hu
    obtain ⟨cw, hcw, rfl⟩ := frontier_sub _ hu
    exact ⟨cw, wf_of_ff _ (candW_finite D δ hWf a) hcw hu, rfl⟩
  set WA := ⋃ a, weightAction D δ Wn a
  have hWAf : WA.Finite :=
    Set.finite_iUnion (fun a => (candW_finite D δ hWf a).subset (hAsub a))
  set V' := evaluate '' WA
  have hV'f : V'.Finite := hWAf.image _
  set Vf := ⋃ a, functionFrontier (evaluate '' candW D δ V a)
  have step1 : functionFrontier (evaluate '' weightFrontier WA) = functionFrontier V' := by
    apply sandwich V' _ hV'f (polyIm _) (Set.image_mono (fun w hw => hw.1))
    intro u hu
    obtain ⟨w, hw, rfl⟩ := frontier_sub _ hu
    exact ⟨w, wf_of_ff _ hWAf hw hu, rfl⟩
  have hVfV' : Vf ⊆ V' := by
    intro u hu
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hu
    rw [hFY a] at ha
    obtain ⟨w, hw, rfl⟩ := hAsup a ha
    exact ⟨w, Set.mem_iUnion.2 ⟨a, hw⟩, rfl⟩
  have step2 : functionFrontier Vf = functionFrontier V' := by
    apply sandwich V' Vf hV'f (polyIm _) hVfV'
    intro c hc
    obtain ⟨w, hw, rfl⟩ := frontier_sub _ hc
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hw
    have hcY : evaluate w ∈ Y' a := ⟨w, hAsub a ha, rfl⟩
    have hXa : functionFrontier (V' ∩ Y' a) = functionFrontier (Y' a) := by
      apply sandwich (Y' a) _ (hY'f a) (polyIm _) Set.inter_subset_right
      intro u hu
      refine ⟨?_, frontier_sub _ hu⟩
      obtain ⟨w', hw', rfl⟩ := hAsup a hu
      exact ⟨w', Set.mem_iUnion.2 ⟨a, hw'⟩, rfl⟩
    have hc' : evaluate w ∈ functionFrontier (V' ∩ Y' a) :=
      frontier_restrict Set.inter_subset_left ⟨hc.1, hcY⟩ hc
    rw [hXa, ← hFY a] at hc'
    exact Set.mem_iUnion.2 ⟨a, hc'⟩
  refine ⟨hWAf.subset (fun w hw => hw.1), ?_⟩
  have : (⋃ a, functionAction M Un a) = Vf := by
    simp only [Vf, hact]
  rw [this, step2, ← step1]

end Step

end BWLAux

open BWLAux in
theorem solution {A S : Type} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S]
    (T : ℕ)
    (M : HiddenModel Theta A S) (hM : M.Valid)
    (D : PolynomialData A S) (hA1 : D.Represents M)
    (B : TerminalData) (hA2 : B.Valid) :
    functionStages M B 0 = (B.functions : Set ValueFunction) ∧
    weightStages D M.discount B 0 = B.weight '' (B.functions : Set ValueFunction) ∧
    ∀ n : ℕ, n < T →
      weightStages D M.discount B (n + 1) =
        weightFrontier (⋃ a, weightAction D M.discount (weightStages D M.discount B n) a) ∧
      (∀ a : A,
        weightAction D M.discount (weightStages D M.discount B n) a =
          weightFrontier {w | ∃ next : S → Weight,
            (∀ s, next s ∈ weightStages D M.discount B n) ∧
            w = expectedWeight D a + Polynomial.C M.discount *
              ∑ s, D.probability a s * next s}) ∧
      functionStages M B (n + 1) =
        functionFrontier (evaluate '' weightStages D M.discount B (n + 1)) := by
  have inv : ∀ n, (weightStages D M.discount B n).Finite ∧
      functionStages M B n = functionFrontier (evaluate '' weightStages D M.discount B n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨B.functions.finite_toSet.image _, ?_⟩
      have h0 : evaluate '' weightStages D M.discount B 0 = (B.functions : Set ValueFunction) := by
        show evaluate '' (B.weight '' (B.functions : Set ValueFunction)) = _
        rw [Set.image_image]
        conv_rhs => rw [← Set.image_id (B.functions : Set ValueFunction)]
        exact Set.image_congr (fun u hu => hA2.2.2 u hu)
      rw [h0, hA2.2.1]; rfl
    | succ n ih =>
      obtain ⟨hf, hU⟩ := ih
      exact step M hM D hA1 _ hf _ hU
  refine ⟨rfl, rfl, fun n _ => ⟨rfl, fun a => rfl, (inv (n+1)).2⟩⟩
