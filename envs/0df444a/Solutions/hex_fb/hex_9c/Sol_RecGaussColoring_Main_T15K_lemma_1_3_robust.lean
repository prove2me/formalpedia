-- Prove2me | solution 1 for RecGaussColoring.Main.T15K.lemma_1_3_robust
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:09:52.763223+00:00
-- url     : https://prove2.me/submissions/a84bdbf2-bc2d-43f7-95a9-84a97ae7eaef

import Definitions.hex_51.hex_34.Def_RecGaussColoring_T15K_Robust

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory
noncomputable section

namespace RecGaussColoring.Main.T15K13
open RecGaussColoring.Main.T15K

/-- the pair (⟪g,u⟫, projectOff u g) as a continuous linear map. -/
def pairCLM {d : ℕ} (u : Space d) : Space d →L[ℝ] ℝ × Space d :=
  (innerSL ℝ u).prod (ContinuousLinearMap.id ℝ (Space d) - (innerSL ℝ u).smulRight u)

lemma pairCLM_apply {d : ℕ} (u g : Space d) : pairCLM u g = (⟪u, g⟫, projectOff u g) := by
  simp [pairCLM, projectOff, real_inner_comm]

lemma cov_inner_std {d : ℕ} (a b : Space d) :
    cov[fun g : Space d => ⟪a, g⟫, fun g => ⟪b, g⟫; stdGaussian (Space d)] = ⟪a, b⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  rfl

lemma indep_proj {d : ℕ} (u : Space d) (hu : ‖u‖ = 1) :
    IndepFun (fun g : Space d => ⟪u, g⟫) (projectOff u) (stdGaussian (Space d)) := by
  have hG : HasGaussianLaw (fun g : Space d => (⟪u, g⟫, projectOff u g)) (stdGaussian (Space d)) := by
    have := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian (Space d))).map_fun (pairCLM u)
    simpa [pairCLM_apply] using this
  refine hG.indepFun_of_covariance_inner fun x y => ?_
  have h1 : (fun g : Space d => ⟪x, ⟪u, g⟫⟫) = fun g => ⟪x • u, g⟫ := by
    funext g; simp [real_inner_smul_left, mul_comm]
  have h2 : (fun g : Space d => ⟪y, projectOff u g⟫) = fun g => ⟪y - ⟪y, u⟫ • u, g⟫ := by
    funext g; simp [projectOff, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm]; ring
  rw [h1, h2, cov_inner_std]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  simp [inner_sub_right, real_inner_smul_right, real_inner_comm, hu]; ring

lemma map_inner_std {d : ℕ} (u : Space d) (hu : ‖u‖ = 1) :
    (stdGaussian (Space d)).map (fun g => ⟪u, g⟫) = gaussianReal 0 1 := by
  have hX : HasGaussianLaw (fun g : Space d => ⟪u, g⟫) (stdGaussian (Space d)) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian (Space d))).map_fun (innerSL ℝ u)
  rw [hX.map_eq_gaussianReal]
  have hmean : (stdGaussian (Space d))[fun g => ⟪u, g⟫] = 0 := by
    have := integral_strongDual_stdGaussian (E := Space d) (innerSL ℝ u)
    simpa using this
  have hvar : Var[fun g : Space d => ⟪u, g⟫; stdGaussian (Space d)] = 1 := by
    rw [← covariance_self (by fun_prop), cov_inner_std, real_inner_self_eq_norm_sq, hu]; norm_num
  rw [hmean, hvar]; simp

lemma prob_inner_ge {d : ℕ} (u : Space d) (hu : ‖u‖ = 1) (t : ℝ) :
    gaussProb {g : Space d | t ≤ ⟪g, u⟫} = PhiTail t := by
  have hset : {g : Space d | t ≤ ⟪g, u⟫} = (fun g => ⟪u, g⟫) ⁻¹' Set.Ici t := by
    ext g; simp [real_inner_comm]
  unfold gaussProb
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Ici, map_inner_std u hu]
  unfold PhiTail Cohen2019.Robust.Phi
  rw [cdf_eq_real, ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  congr 1
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]

variable (I : Graph3) {d : ℕ} (v : Fin I.n → Space d) (t : ℝ) (s : ℝ)

/-- robust cover predicate. -/
def RCov (W : Finset (Fin I.n)) : Prop := ∀ i ∈ W, IsCover (robustDirections I v W i) s (1/4)

/-- vertices of `S` that have a neighbour in `S ∩ Wof i`. -/
def bad (Wof : Fin I.n → Finset (Fin I.n)) (S : Finset (Fin I.n)) : Finset (Fin I.n) := by
  classical exact S.filter (fun i => ∃ j ∈ S, j ∈ Wof i ∧ I.G.Adj i j)

lemma peel_aux (hno : ∀ W : Finset (Fin I.n), W.Nonempty → ¬ RCov I v s W)
    (W : Finset (Fin I.n)) :
    ∃ Wof : Fin I.n → Finset (Fin I.n),
      (∀ i ∈ W, ¬ IsCover (robustDirections I v (Wof i) i) s (1/4)) ∧
      ∀ i ∈ W, ∀ j ∈ W, I.G.Adj i j → j ∈ Wof i ∨ i ∈ Wof j := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ∅, by simp, by simp⟩
    · have hnc := hno W hne
      unfold RCov at hnc
      push Not at hnc
      obtain ⟨x, hxW, hx⟩ := hnc
      obtain ⟨Wof', h1, h2⟩ := ih (W.erase x) (Finset.erase_ssubset hxW)
      refine ⟨fun k => if k = x then W else Wof' k, ?_, ?_⟩
      · intro i hi
        by_cases hix : i = x
        · subst hix; simpa using hx
        · simpa [hix] using h1 i (Finset.mem_erase.2 ⟨hix, hi⟩)
      · intro i hi j hj hij
        by_cases hix : i = x
        · left; simp [hix, hj]
        · by_cases hjx : j = x
          · right; simp [hjx, hi]
          · simpa [hix, hjx] using h2 i (Finset.mem_erase.2 ⟨hix, hi⟩) j
              (Finset.mem_erase.2 ⟨hjx, hj⟩) hij

lemma card_matched_le (Wof : Fin I.n → Finset (Fin I.n))
    (hW : ∀ i j, I.G.Adj i j → j ∈ Wof i ∨ i ∈ Wof j)
    (S : Finset (Fin I.n)) (Mt : Finset (Sym2 (Fin I.n))) (hMt : IsMatchingOn I S Mt) :
    (matchedVertices Mt).card ≤ 2 * (bad I Wof S).card := by
  classical
  have h1 : (matchedVertices Mt).card ≤ 2 * Mt.card := by
    unfold matchedVertices
    refine (Finset.card_biUnion_le).trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ => ?_
    induction e using Sym2.ind with
    | h a b =>
      simp only [Sym2.toFinset_mk_eq]
      exact (Finset.card_insert_le _ _).trans (by simp)
  have h2 : Mt.card ≤ (bad I Wof S).card := by
    refine Finset.card_le_card_of_forall_subsingleton (fun e a => a ∈ e) ?_ ?_
    · intro e he
      obtain ⟨hedge, hS⟩ := hMt.1 e he
      induction e using Sym2.ind with
      | h a b =>
        have hab : I.G.Adj a b := by simpa using hedge
        have ha : a ∈ S := hS a (Sym2.mem_mk_left a b)
        have hb : b ∈ S := hS b (Sym2.mem_mk_right a b)
        rcases hW a b hab with h | h
        · exact ⟨a, by unfold bad; simp only [Finset.mem_filter]; exact ⟨ha, b, hb, h, hab⟩,
            Sym2.mem_mk_left a b⟩
        · exact ⟨b, by unfold bad; simp only [Finset.mem_filter]; exact ⟨hb, a, ha, h, hab.symm⟩,
            Sym2.mem_mk_right a b⟩
    · intro a _ e₁ he₁ e₂ he₂
      simp only [Set.mem_setOf_eq, Finset.coe_filter] at he₁ he₂
      by_contra hne
      have hd := hMt.2 e₁ he₁.1 e₂ he₂.1 hne
      exact Finset.disjoint_left.1 hd (by simpa using he₁.2) (by simpa using he₂.2)
  omega

lemma output_card_ge (Wof : Fin I.n → Finset (Fin I.n))
    (hW : ∀ i j, I.G.Adj i j → j ∈ Wof i ∨ i ∈ Wof j)
    (M : MatchingSelector I) (hM : ValidSelector I M) (S : Finset (Fin I.n)) :
    (S.card : ℝ) - 2 * (bad I Wof S).card ≤ (kmsOutput I M S).card := by
  have h1 := card_matched_le I Wof hW S (M S) (hM S).1
  have h2 : S.card ≤ (kmsOutput I M S).card + (matchedVertices (M S)).card :=
    Finset.card_le_card_sdiff_add_card
  have : (S.card : ℝ) ≤ (kmsOutput I M S).card + 2 * (bad I Wof S).card := by
    exact_mod_cast h2.trans (by omega)
  linarith

lemma measurableSet_sel_eq (S : Finset (Fin I.n)) :
    MeasurableSet {g : Space d | selected v t g = S} := by
  classical
  have : {g : Space d | selected v t g = S} = ⋂ i, {g | (t ≤ ⟪g, v i⟫ ↔ i ∈ S)} := by
    ext g; simp [selected, Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ S
  · simp only [hi, iff_true]
    exact measurableSet_le measurable_const (by fun_prop : Measurable fun g : Space d => ⟪g, v i⟫)
  · simp only [hi, iff_false]
    exact (measurableSet_le measurable_const
      (by fun_prop : Measurable fun g : Space d => ⟪g, v i⟫)).compl

lemma sum_sel (p : Finset (Fin I.n) → Prop) [DecidablePred p] :
    ∑ S : Finset (Fin I.n), gaussProb {g : Space d | selected v t g = S} * (if p S then 1 else 0)
      = gaussProb {g : Space d | p (selected v t g)} := by
  classical
  have hset : {g : Space d | p (selected v t g)} =
      ⋃ S ∈ (Finset.univ.filter p), {g | selected v t g = S} := by
    ext g; simp
  unfold gaussProb
  rw [hset, measureReal_biUnion_finset]
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => ?_; split_ifs <;> simp
  · intro S₁ _ S₂ _ hne
    exact Set.disjoint_left.2 fun g h1 h2 => hne (h1.symm.trans h2)
  · intro S _; exact measurableSet_sel_eq I v t S

/-- the key inequality: both endpoints selected forces a large normalized direction. -/
lemma key_ineq (κ a X Y t : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/2) (ha : |a + 1/2| ≤ κ)
    (ht : 0 < t) (hX : t ≤ X) (hY : t ≤ Y) :
    t * Real.sqrt ((3/2 - κ)/(1/2 + κ)) ≤ (1 / Real.sqrt (1 - a^2)) * (Y - a * X) := by
  rw [abs_le] at ha
  have ha1 : a < 0 := by linarith [ha.2]
  have ha2 : -1 < a := by linarith [ha.1]
  have hp2 : 0 < 1 - a^2 := by nlinarith
  have hp : 0 < Real.sqrt (1 - a^2) := Real.sqrt_pos.2 hp2
  have hpos : 0 < 1/2 + κ := by linarith
  set f := (3/2 - κ)/(1/2 + κ) with hf
  have hf0 : 0 ≤ f := div_nonneg (by linarith) hpos.le
  have hf1 : f * (1 + a) ≤ 1 - a := by
    have h1 : f * (1 + a) ≤ f * (1/2 + κ) := mul_le_mul_of_nonneg_left (by linarith [ha.2]) hf0
    have h2 : f * (1/2 + κ) = 3/2 - κ := by rw [hf]; field_simp
    linarith [ha.2]
  have hsq : Real.sqrt f * Real.sqrt (1 - a^2) ≤ 1 - a := by
    rw [← Real.sqrt_mul hf0]
    rw [Real.sqrt_le_left (by linarith)]
    have : f * (1 - a^2) = (f * (1 + a)) * (1 - a) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hf1 (by linarith : (0:ℝ) ≤ 1 - a)
    nlinarith
  have hYX : t * (1 - a) ≤ Y - a * X := by nlinarith
  rw [one_div_mul_eq_div, le_div_iff₀ hp]
  have hs0 := Real.sqrt_nonneg f
  calc t * Real.sqrt f * Real.sqrt (1 - a^2) = t * (Real.sqrt f * Real.sqrt (1 - a^2)) := by ring
    _ ≤ t * (1 - a) := mul_le_mul_of_nonneg_left hsq ht.le
    _ ≤ Y - a * X := hYX

lemma bad_prob (hv1 : ∀ i, ‖v i‖ = 1) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/2)
    (hv : ∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ κ) (ht : 0 < t)
    (Wof : Fin I.n → Finset (Fin I.n)) (i : Fin I.n)
    (hcov : ¬ IsCover (robustDirections I v (Wof i) i) (t * Real.sqrt ((3/2 - κ)/(1/2 + κ))) (1/4)) :
    gaussProb {g : Space d | i ∈ bad I Wof (selected v t g)} ≤ PhiTail t * (1/4) := by
  classical
  set s := t * Real.sqrt ((3/2 - κ)/(1/2 + κ)) with hs
  set u := v i with hu_def
  have hu : ‖u‖ = 1 := hv1 i
  set L := robustDirections I v (Wof i) i with hL
  have horth : ∀ x ∈ L, ⟪x, u⟫ = 0 := by
    intro x hx
    simp only [hL, robustDirections, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨j, ⟨_, hij⟩, rfl⟩ := hx
    have h2 : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv1 i]; norm_num
    simp only [normalizedDirection, hu_def, real_inner_smul_left, inner_sub_left, h2,
      real_inner_comm (v i) (v j)]
    ring
  set B : Set (Space d) := {h | ∃ x ∈ L, s ≤ ⟪h, x⟫} with hB
  have hBm : MeasurableSet B := by
    have : B = ⋃ x ∈ L, {h : Space d | s ≤ ⟪h, x⟫} := by ext; simp [hB]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun x _ => measurableSet_le measurable_const (by fun_prop)
  have hsub : {g : Space d | i ∈ bad I Wof (selected v t g)} ⊆
      (fun g => ⟪u, g⟫) ⁻¹' Set.Ici t ∩ projectOff u ⁻¹' B := by
    intro g hg
    simp only [bad, selected, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hg
    obtain ⟨hti, j, htj, hjW, hij⟩ := hg
    refine ⟨by simpa [real_inner_comm, hu_def] using hti, ?_⟩
    have hmem : normalizedDirection v i j ∈ L := by
      simp only [hL, robustDirections, Finset.mem_image, Finset.mem_filter]
      exact ⟨j, ⟨hjW, hij⟩, rfl⟩
    refine ⟨normalizedDirection v i j, hmem, ?_⟩
    have hx0' : ⟪u, normalizedDirection v i j⟫ = 0 := by rw [real_inner_comm]; exact horth _ hmem
    have hproj : ⟪projectOff u g, normalizedDirection v i j⟫ = ⟪g, normalizedDirection v i j⟫ := by
      simp [projectOff, inner_sub_left, real_inner_smul_left, hx0']
    rw [hproj]
    have : ⟪g, normalizedDirection v i j⟫ =
        (1 / Real.sqrt (1 - ⟪v i, v j⟫^2)) * (⟪g, v j⟫ - ⟪v i, v j⟫ * ⟪g, v i⟫) := by
      simp [normalizedDirection, inner_sub_right, real_inner_smul_right]
    rw [this]
    exact key_ineq κ _ _ _ t hκ0 hκ (hv i j hij) ht hti htj
  have hind := (indep_proj u hu).measure_inter_preimage_eq_mul (Set.Ici t) B measurableSet_Ici hBm
  have hE1 : gaussProb ((fun g : Space d => ⟪u, g⟫) ⁻¹' Set.Ici t) = PhiTail t := by
    rw [← prob_inner_ge u hu t]; congr 1; ext g; simp [real_inner_comm]
  have hE2 : gaussProb (projectOff u ⁻¹' B) < 1/4 := by
    have : projectOff u ⁻¹' B = {g | ∃ x ∈ L, s ≤ ⟪g, x⟫} := by
      ext g
      simp only [Set.mem_preimage, hB, Set.mem_setOf_eq]
      refine exists_congr fun x => and_congr_right fun hx => ?_
      have hx0 := horth x hx
      have hx0' : ⟪u, x⟫ = 0 := by rw [real_inner_comm]; exact hx0
      have : ⟪projectOff u g, x⟫ = ⟪g, x⟫ := by
        simp [projectOff, inner_sub_left, real_inner_smul_left, hx0']
      rw [this]
    rw [this]; unfold IsCover at hcov; exact lt_of_not_ge hcov
  have hmeas : gaussProb ((fun g : Space d => ⟪u, g⟫) ⁻¹' Set.Ici t ∩ projectOff u ⁻¹' B)
      = PhiTail t * gaussProb (projectOff u ⁻¹' B) := by
    unfold gaussProb at hE1 ⊢
    rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hE1]
  calc gaussProb {g : Space d | i ∈ bad I Wof (selected v t g)}
      ≤ gaussProb ((fun g : Space d => ⟪u, g⟫) ⁻¹' Set.Ici t ∩ projectOff u ⁻¹' B) :=
        measureReal_mono hsub
    _ = PhiTail t * gaussProb (projectOff u ⁻¹' B) := hmeas
    _ ≤ PhiTail t * (1/4) := by
        have : 0 ≤ PhiTail t := by rw [← hE1]; exact measureReal_nonneg
        exact mul_le_mul_of_nonneg_left hE2.le this

lemma card_eq_sum {n : ℕ} (S : Finset (Fin n)) :
    (S.card : ℝ) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by
  rw [Finset.sum_boole]; simp

lemma sum_card_weighted (f : Finset (Fin I.n) → Finset (Fin I.n)) :
    ∑ S : Finset (Fin I.n), gaussProb {g : Space d | selected v t g = S} * ((f S).card : ℝ)
      = ∑ i, gaussProb {g : Space d | i ∈ f (selected v t g)} := by
  classical
  simp_rw [card_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_sel I v t (fun S => i ∈ f S)

lemma main (hv1 : ∀ i, ‖v i‖ = 1) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/2)
    (hv : ∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ κ) (ht : 0 < t)
    (M : MatchingSelector I) (hM : ValidSelector I M) :
    (I.n : ℝ)/2 * PhiTail t ≤ kmsExpectation I v t M ∨
      ∃ W : Finset (Fin I.n), W.Nonempty ∧ ∀ i ∈ W,
        IsCover (robustDirections I v W i) (t * Real.sqrt ((3/2 - κ)/(1/2 + κ))) (1/4) := by
  classical
  set s := t * Real.sqrt ((3/2 - κ)/(1/2 + κ)) with hs
  by_cases hex : ∃ W : Finset (Fin I.n), W.Nonempty ∧ RCov I v s W
  · exact Or.inr hex
  left
  have hno : ∀ W : Finset (Fin I.n), W.Nonempty → ¬ RCov I v s W :=
    fun W hW hL => hex ⟨W, hW, hL⟩
  obtain ⟨Wof, h1, h2⟩ := peel_aux I v s hno Finset.univ
  have hW : ∀ i j, I.G.Adj i j → j ∈ Wof i ∨ i ∈ Wof j :=
    fun i j h => h2 i (Finset.mem_univ _) j (Finset.mem_univ _) h
  have hP : ∀ S : Finset (Fin I.n), 0 ≤ gaussProb {g : Space d | selected v t g = S} :=
    fun _ => measureReal_nonneg
  have step1 : ∑ S : Finset (Fin I.n), gaussProb {g : Space d | selected v t g = S} *
      ((S.card : ℝ) - 2 * (bad I Wof S).card) ≤ kmsExpectation I v t M := by
    unfold kmsExpectation
    exact Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (output_card_ge I Wof hW M hM S) (hP S)
  have hS : ∑ S : Finset (Fin I.n), gaussProb {g : Space d | selected v t g = S} * (S.card : ℝ)
      = I.n * PhiTail t := by
    have := sum_card_weighted I v t id
    simp only [id] at this
    rw [this]
    have : ∀ i, gaussProb {g : Space d | i ∈ selected v t g} = PhiTail t := by
      intro i
      rw [← prob_inner_ge (v i) (hv1 i) t]
      congr 1; ext g; simp [selected]
    simp [this]
  have hB : ∑ S : Finset (Fin I.n), gaussProb {g : Space d | selected v t g = S} *
      ((bad I Wof S).card : ℝ) ≤ I.n * (PhiTail t * (1/4)) := by
    rw [sum_card_weighted I v t (bad I Wof)]
    calc _ ≤ ∑ _i : Fin I.n, PhiTail t * (1/4) :=
          Finset.sum_le_sum fun i _ => bad_prob I v t hv1 κ hκ0 hκ hv ht Wof i (h1 i (Finset.mem_univ _))
      _ = _ := by simp
  have hsplit : ∑ S : Finset (Fin I.n), gaussProb {g : Space d | selected v t g = S} *
      ((S.card : ℝ) - 2 * (bad I Wof S).card) =
      ∑ S : Finset (Fin I.n), gaussProb {g : Space d | selected v t g = S} * (S.card : ℝ) -
      2 * ∑ S : Finset (Fin I.n), gaussProb {g : Space d | selected v t g = S} *
        ((bad I Wof S).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  have hΦ : 0 ≤ PhiTail t := by
    unfold PhiTail Cohen2019.Robust.Phi
    linarith [cdf_le_one (gaussianReal 0 1) t]
  have hn : (0:ℝ) ≤ I.n := Nat.cast_nonneg _
  have : (I.n : ℝ)/2 * PhiTail t ≤ I.n * PhiTail t - 2 * (I.n * (PhiTail t * (1/4))) := by
    nlinarith [mul_nonneg hn hΦ]
  linarith

end RecGaussColoring.Main.T15K13

theorem solution (I : RecGaussColoring.Main.Graph3) (d : ℕ)
    (v : Fin I.n → RecGaussColoring.Main.Space d)
    (hv1 : ∀ i, ‖v i‖ = 1) (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/2)
    (hv : ∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ κ) (t : ℝ) (ht : 0 < t)
    (M : RecGaussColoring.Main.MatchingSelector I) (hM : RecGaussColoring.Main.ValidSelector I M) :
  (I.n : ℝ)/2 * RecGaussColoring.Main.PhiTail t ≤ RecGaussColoring.Main.kmsExpectation I v t M ∨
    ∃ W : Finset (Fin I.n), W.Nonempty ∧ ∀ i ∈ W,
      RecGaussColoring.Main.IsCover (RecGaussColoring.Main.T15K.robustDirections I v W i)
        (t * Real.sqrt ((3/2 - κ)/(1/2 + κ))) (1/4) :=
  RecGaussColoring.Main.T15K13.main I v t hv1 κ hκ0 hκ hv ht M hM
