-- Prove2me | solution 1 for NuclearTensor.Membership.nuclear_ball_identity
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:43:55.340792+00:00
-- url     : https://prove2.me/submissions/157f9a70-abe0-4eb5-8035-35270ba13a75

import Definitions.hex_a6.hex_d3.Def_NuclearTensor_Membership_Optimization

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal

namespace NuclearTensor.Membership

theorem nt_compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · subst h; simp
  set n := Module.finrank ℝ E + 1
  let f : (Fin n → ℝ) × (Fin n → E) → E := fun q => ∑ i, q.1 i • q.2 i
  have hK : IsCompact (stdSimplex ℝ (Fin n) ×ˢ Set.pi Set.univ (fun _ : Fin n => s)) :=
    (isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hs)
  have hf : Continuous f := by fun_prop
  have heq : convexHull ℝ s = f '' (stdSimplex ℝ (Fin n) ×ˢ Set.pi Set.univ (fun _ => s)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hzs, hai, hw0, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hc : Fintype.card ι ≤ n :=
        hai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      let e : ι ↪ Fin n := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hc)
      have hinj : Function.Injective e := e.injective
      let W : Fin n → ℝ := Function.extend e w 0
      let Z : Fin n → E := Function.extend e z (fun _ => p)
      have hW : ∀ i, W (e i) = w i := fun i => hinj.extend_apply _ _ _
      have hZ : ∀ i, Z (e i) = z i := fun i => hinj.extend_apply _ _ _
      have hWo : ∀ j, j ∉ Finset.univ.map e → W j = 0 := by
        intro j hj
        simp only [W]
        rw [Function.extend_apply' _ _ _
          (by rintro ⟨i, rfl⟩; exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i)))]
        rfl
      have hsum : ∀ g : Fin n → E, (∀ j, j ∉ Finset.univ.map e → g j = 0) →
          ∑ j, g j = ∑ i, g (e i) := by
        intro g hg
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
          (fun j _ hj => hg j hj), Finset.sum_map]
      have hsumR : ∀ g : Fin n → ℝ, (∀ j, j ∉ Finset.univ.map e → g j = 0) →
          ∑ j, g j = ∑ i, g (e i) := by
        intro g hg
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
          (fun j _ hj => hg j hj), Finset.sum_map]
      refine ⟨(W, Z), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro j
        show 0 ≤ W j
        by_cases hj : j ∈ Finset.univ.map e
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
          rw [hW]; exact (hw0 i).le
        · rw [hWo j hj]
      · show ∑ j, W j = 1
        rw [hsumR W hWo]; simpa [hW] using hw1
      · intro j _
        show Z j ∈ s
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [hZ]; exact hzs ⟨i, rfl⟩
        · simp only [Z]; rw [Function.extend_apply' _ _ _ hj]; exact hp
      · simp only [f]
        rw [hsum (fun j => W j • Z j) (fun j hj => by simp [hWo j hj])]
        simpa [hW, hZ] using hx
    · rintro x ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw0 i) hw1
        (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))
  rw [heq]
  exact hK.image hf

theorem nt_entry_smul {n : ℕ} (c : ℝ) (x : Vec n) (i : ℕ) :
    entry (c • x) i = c * entry x i := by
  unfold entry; split_ifs <;> simp

theorem nt_product_smul {ds : List ℕ} (x y : Tuple ds) (c : ℕ → ℝ)
    (h : ∀ j < ds.length, y j = c j • x j) :
    product y = (∏ j : Fin ds.length, c j) • product x := by
  ext I
  simp only [product, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [h j j.2, nt_entry_smul]

theorem nt_product_congr {ds : List ℕ} (x y : Tuple ds)
    (h : ∀ j < ds.length, y j = x j) : product y = product x := by
  have := nt_product_smul x y (fun _ => 1) (fun j hj => by simp [h j hj])
  simpa using this

/-- A fixed unit vector in each positive dimension. -/
def ntUnit (n : ℕ) : Vec n :=
  if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ 1 else 0

theorem nt_norm_unit {n : ℕ} (h : 0 < n) : ‖ntUnit n‖ = 1 := by
  simp [ntUnit, h]

theorem nt_atoms_iff {ds : List ℕ} (hL : 0 < ds.length)
    (hpos : ∀ j < ds.length, 0 < ds.getD j 0) (M : Tensor ds) :
    M ∈ atoms (fun j => unitBall (ds.getD j 0)) ↔
      ∃ c : ℝ, |c| ≤ 1 ∧ ∃ u : Tuple ds, unitFactors u ∧ M = c • product u := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    classical
    let u : Tuple ds := fun j => if x j = 0 then ntUnit _ else ‖x j‖⁻¹ • x j
    refine ⟨∏ j : Fin ds.length, ‖x j‖, ?_, u, ?_, ?_⟩
    · rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hx j j.2)
    · intro j hj
      by_cases h0 : x j = 0
      · simp only [u, h0, if_true]; exact nt_norm_unit (hpos j hj)
      · simp only [u, h0, if_false]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · refine nt_product_smul u x (fun j => ‖x j‖) fun j _ => ?_
      by_cases h0 : x j = 0
      · simp [u, h0]
      · simp only [u, h0, if_false]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  · rintro ⟨c, hc, u, hu, rfl⟩
    classical
    let y : Tuple ds := fun j => if j = 0 then c • u j else u j
    refine ⟨y, ?_, ?_⟩
    · intro j hj
      show ‖y j‖ ≤ 1
      by_cases h0 : j = 0
      · subst h0
        simp only [y, if_true]
        rw [norm_smul, Real.norm_eq_abs, hu 0 hj, mul_one]; exact hc
      · simp only [y, h0, if_false]; rw [hu j hj]
    · rw [nt_product_smul u y (fun j => if j = 0 then c else 1)
        (fun j _ => by by_cases h0 : j = 0 <;> simp [y, h0])]
      congr 1
      rw [Finset.prod_eq_single ⟨0, hL⟩]
      · simp
      · intro b _ hb
        have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · simp

theorem nt_atoms_compact {ds : List ℕ} :
    IsCompact (atoms (fun j => unitBall (ds.getD j 0))) := by
  classical
  let C : (j : ℕ) → Set (Vec (ds.getD j 0)) :=
    fun j => if j < ds.length then Metric.closedBall 0 1 else {0}
  have hC : IsCompact (Set.pi Set.univ C) := by
    apply isCompact_univ_pi
    intro j
    simp only [C]
    split_ifs
    · exact isCompact_closedBall 0 1
    · exact isCompact_singleton
  have hcont : Continuous (product : Tuple ds → Tensor ds) := by
    unfold product
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro I
    apply continuous_finsetProd
    intro j _
    unfold entry
    split_ifs
    · exact (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply _))
    · exact continuous_const
  have heq : atoms (fun j => unitBall (ds.getD j 0)) = product '' Set.pi Set.univ C := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨fun j => if j < ds.length then x j else 0, ?_, ?_⟩
      · intro j _
        simp only [C]
        split_ifs with hj
        · simpa [unitBall] using hx j hj
        · rfl
      · apply nt_product_congr; intro j hj; simp [hj]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      intro j hj
      have := hx j (Set.mem_univ j)
      simp only [C, hj, if_true] at this
      simpa [unitBall] using this
  rw [heq]
  exact hC.image hcont

theorem nt_ball_eq {ds : List ℕ} (hL : 0 < ds.length)
    (hpos : ∀ j < ds.length, 0 < ds.getD j 0) :
    nuclearBall ds = productHull (fun j => unitBall (ds.getD j 0)) := by
  classical
  set A := atoms (fun j => unitBall (ds.getD j 0)) with hA
  -- the fixed unit tuple
  have hue : unitFactors (fun j => ntUnit (ds.getD j 0) : Tuple ds) :=
    fun j hj => nt_norm_unit (hpos j hj)
  have hmem : ∀ (c : ℝ) (u : Tuple ds), |c| ≤ 1 → unitFactors u →
      c • product u ∈ convexHull ℝ A := fun c u hc hu =>
    subset_convexHull ℝ A ((nt_atoms_iff hL hpos _).2 ⟨c, hc, u, hu, rfl⟩)
  -- absolutely convex combinations of unit atoms lie in the hull
  have habs : ∀ (r : ℕ) (μ : Fin r → ℝ) (x : Fin r → Tuple ds), (∀ t, unitFactors (x t)) →
      ∑ t, |μ t| ≤ 1 → ∑ t, μ t • product (x t) ∈ convexHull ℝ A := by
    intro r μ x hx hS
    let W : Option (Fin r) → ℝ := fun o => o.elim (1 - ∑ t, |μ t|) (fun t => |μ t|)
    let Z : Option (Fin r) → Tensor ds := fun o => o.elim 0
      (fun t => (if 0 ≤ μ t then (1 : ℝ) else -1) • product (x t))
    have hsum := (convex_convexHull ℝ A).sum_mem (t := Finset.univ) (w := W) (z := Z)
      (fun o _ => by
        cases o with
        | none => simp [W]; linarith
        | some t => simp [W])
      (by simp [W, Fintype.sum_option])
      (fun o _ => by
        cases o with
        | none =>
          have := hmem 0 _ (by simp) hue
          simpa [Z] using this
        | some t =>
          apply hmem _ _ _ (hx t)
          split_ifs <;> simp)
    convert hsum using 1
    rw [Fintype.sum_option]
    simp only [W, Z, Option.elim, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul]
    congr 1
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  apply Set.Subset.antisymm
  · intro M hM
    have key : ∀ ε : ℝ, 0 < ε → (1 + ε)⁻¹ • M ∈ convexHull ℝ A := by
      intro ε hε
      have hlt : sInf (decompositionCosts M) < ENNReal.ofReal (1 + ε) := by
        refine lt_of_le_of_lt hM ?_
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      obtain ⟨c, ⟨r, lam, x, hu, hMx, rfl⟩, hclt⟩ := sInf_lt_iff.1 hlt
      have hS : ∑ t, |lam t| < 1 + ε := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hclt
      have h1 : (1 + ε)⁻¹ • M = ∑ t, ((1 + ε)⁻¹ * lam t) • product (x t) := by
        rw [hMx, Finset.smul_sum]
        simp only [smul_smul]
      rw [h1]
      apply habs r _ x hu
      have hpos' : 0 < (1 + ε)⁻¹ := by positivity
      simp only [abs_mul, abs_of_pos hpos']
      rw [← Finset.mul_sum]
      rw [inv_mul_le_iff₀ (by linarith)]
      linarith
    have hcl : IsClosed (convexHull ℝ A) := (nt_compact_hull nt_atoms_compact).isClosed
    let g : ℝ → Tensor ds := fun ε => (1 + ε)⁻¹ • M
    have hg : ContinuousAt g 0 := by
      show ContinuousAt (fun ε : ℝ => (1 + ε)⁻¹ • M) 0
      exact ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num)).smul continuousAt_const
    have ht := hg.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : g 0 = M := by simp [g]
    rw [h0] at ht
    refine hcl.mem_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
    exact key _ (by positivity)
  · intro M hM
    change M ∈ convexHull ℝ A at hM
    rw [mem_convexHull_iff_exists_fintype] at hM
    obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := hM
    choose c hc u hu hzu using fun i => (nt_atoms_iff hL hpos _).1 (hz i)
    let e := Fintype.equivFin ι
    show sInf (decompositionCosts _) ≤ 1
    refine sInf_le_of_le ⟨Fintype.card ι, fun t => w (e.symm t) * c (e.symm t),
      fun t => u (e.symm t), fun t => hu _, ?_, rfl⟩ ?_
    · refine Fintype.sum_equiv e _ _ fun i => ?_
      simp only [Equiv.symm_apply_apply]
      rw [hzu i, smul_smul]
    · rw [ENNReal.ofReal_le_one]
      rw [← hw1]
      rw [← Fintype.sum_equiv e (fun i => |w i * c i|) _ (fun i => by simp)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (hw0 i)]
      exact mul_le_of_le_one_right (hw0 i) (hc i)

end NuclearTensor.Membership

open NuclearTensor.Membership in
theorem solution (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    nuclearBall (List.replicate k d) =
      productHull (fun j => unitBall ((List.replicate k d).getD j 0)) := by
  apply nt_ball_eq
  · simpa using hk
  · intro j hj
    simp only [List.length_replicate] at hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_replicate]
    exact hd

#print axioms solution
