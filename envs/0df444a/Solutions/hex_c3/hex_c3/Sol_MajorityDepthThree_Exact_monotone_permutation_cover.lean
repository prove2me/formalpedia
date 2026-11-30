-- Prove2me | solution 1 for MajorityDepthThree.Exact.monotone_permutation_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:47:08.384464+00:00
-- url     : https://prove2.me/submissions/6053134b-2b3b-4995-a9bd-087ff2e6d6bf

import Definitions.hex_12.hex_08.Def_MajorityDepthThree_Exact_Restrictions
import Definitions.hex_b4.hex_cd.Def_MajorityDepthThree_Exact_Circuits

set_option autoImplicit false

namespace MajorityDepthThree.Exact.CIRCAux
theorem circ_mem_transversals {α : Type} [DecidableEq α] (V S : Finset α) (F : CNF α) :
    S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  simp [transversals]

theorem circ_mem_layer {α : Type} [DecidableEq α] (V S : Finset α) (F : CNF α) (t : ℕ) :
    S ∈ layer V F t ↔ S ∈ transversals V F ∧ S.card = t := by
  simp only [layer, Finset.mem_filter]

theorem circ_mem_candidates {n : ℕ} (F : CNF (Fin n)) (t k : ℕ) :
    F ∈ candidates (Finset.univ : Finset (Fin n)) t k ↔
      ValidCNF Finset.univ F ∧ Width k F ∧ Threshold Finset.univ F t := by
  simp [candidates]

/-- A CNF of unit clauses on a fixed `t`-set has exactly one `t`-transversal. -/
theorem circ_thetaMax_pos (n t k : ℕ) (hk : 1 ≤ k) (ht : t ≤ n) :
    0 < thetaMax (Finset.univ : Finset (Fin n)) t k := by
  classical
  obtain ⟨T0, -, hT0⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := t) (by simpa using ht)
  let F0 : CNF (Fin n) := T0.image (fun i => (({i} : Finset (Fin n)), (∅ : Finset (Fin n))))
  have htr : ∀ S, S ∈ transversals Finset.univ F0 ↔ T0 ⊆ S := by
    intro S
    rw [circ_mem_transversals]
    constructor
    · rintro ⟨-, h⟩ i hi
      have := h _ (Finset.mem_image_of_mem _ hi)
      rcases this with h1 | h1
      · obtain ⟨x, hx⟩ := h1
        simp at hx
        rw [← hx.2]; exact hx.1
      · obtain ⟨x, hx⟩ := h1; simp at hx
    · intro h
      refine ⟨Finset.subset_univ _, ?_⟩
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      left; exact ⟨i, by simp [h hi]⟩
  have hcand : F0 ∈ candidates (Finset.univ : Finset (Fin n)) t k := by
    rw [circ_mem_candidates]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      simp
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      simp [Clause.width]; omega
    · intro S hS
      rw [htr] at hS
      rw [← hT0]; exact Finset.card_le_card hS
  have hθ : theta (Finset.univ : Finset (Fin n)) F0 t = 1 := by
    unfold theta
    rw [Finset.card_eq_one]
    refine ⟨T0, ?_⟩
    ext S
    rw [circ_mem_layer, htr, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact (Finset.eq_of_subset_of_card_le h1 (by omega)).symm
    · rintro rfl; exact ⟨le_refl _, hT0⟩
  have : theta (Finset.univ : Finset (Fin n)) F0 t ≤ thetaMax Finset.univ t k :=
    Finset.le_sup (f := fun F => theta Finset.univ F t) hcand
  omega


theorem circ_holds_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Clause (Fin n)) (S : Finset (Fin n)) :
    Clause.Holds (c.1.image σ, c.2.image σ) S ↔ c.Holds (S.image σ.symm) := by
  unfold Clause.Holds
  apply or_congr
  · constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_image] at hx
      obtain ⟨hxS, y, hy, rfl⟩ := hx
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨σ y, hxS, by simp⟩, hy⟩⟩
    · rintro ⟨y, hy⟩
      rw [Finset.mem_inter, Finset.mem_image] at hy
      obtain ⟨⟨x, hxS, rfl⟩, hy⟩ := hy
      exact ⟨x, Finset.mem_inter.mpr ⟨hxS, Finset.mem_image.mpr ⟨σ.symm x, hy, by simp⟩⟩⟩
  · constructor
    · rintro ⟨x, hx⟩
      rw [Finset.mem_sdiff, Finset.mem_image] at hx
      obtain ⟨⟨y, hy, rfl⟩, hxS⟩ := hx
      refine ⟨y, Finset.mem_sdiff.mpr ⟨hy, ?_⟩⟩
      rw [Finset.mem_image]
      rintro ⟨z, hz, hzy⟩
      apply hxS
      have : z = σ y := by rw [← hzy]; simp
      rw [← this]; exact hz
    · rintro ⟨y, hy⟩
      rw [Finset.mem_sdiff] at hy
      refine ⟨σ y, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hy.1, ?_⟩⟩
      intro hS
      exact hy.2 (Finset.mem_image.mpr ⟨σ y, hS, by simp⟩)

theorem circ_mem_T_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : CNF (Fin n)) (S : Finset (Fin n)) :
    S ∈ transversals Finset.univ (permuteCNF σ F) ↔
      S.image σ.symm ∈ transversals Finset.univ F := by
  rw [circ_mem_transversals, circ_mem_transversals]
  simp only [Finset.subset_univ, true_and, permuteCNF]
  constructor
  · intro h c hc
    exact (circ_holds_perm σ c S).mp (h _ (Finset.mem_image_of_mem _ hc))
  · intro h c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    exact (circ_holds_perm σ c S).mpr (h c hc)

theorem circ_T_mono {n : ℕ} (G : CNF (Fin n)) (hm : Monotone G) (S S' : Finset (Fin n))
    (hS : S ∈ transversals Finset.univ G) (hss : S ⊆ S') :
    S' ∈ transversals Finset.univ G := by
  rw [circ_mem_transversals] at hS ⊢
  refine ⟨Finset.subset_univ _, fun c hc => ?_⟩
  rcases hS.2 c hc with h | h
  · left; obtain ⟨x, hx⟩ := h
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hss hx.1, hx.2⟩⟩
  · right; rw [hm c hc] at h; simp at h

theorem circ_perm_valid {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : CNF (Fin n)) (k : ℕ)
    (hv : ValidCNF Finset.univ F) (hw : Width k F) (hm : Monotone F) :
    ValidCNF Finset.univ (permuteCNF σ F) ∧ Width k (permuteCNF σ F) ∧
      Monotone (permuteCNF σ F) := by
  simp only [permuteCNF]
  refine ⟨?_, ?_, ?_⟩
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    refine ⟨Finset.subset_univ _, Finset.subset_univ _, ?_⟩
    exact (Finset.disjoint_image σ.injective).mpr (hv c hc).2.2
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have := hw c hc
    simp only [Clause.width] at this ⊢
    rw [Finset.card_image_of_injective _ σ.injective, Finset.card_image_of_injective _ σ.injective]
    exact this
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    simp [hm c hc]

/-- Permutations sending a `t`-set onto a given one exist. -/
theorem circ_transitive {n : ℕ} (S S' : Finset (Fin n)) (h : S.card = S'.card) :
    ∃ τ : Equiv.Perm (Fin n), S.image τ = S' := by
  classical
  have hc : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ S'} := by
    simp [Fintype.card_coe, h]
  let e : {x // x ∈ S} ≃ {x // x ∈ S'} := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Equiv.extendSubtype_apply_of_mem e x hx]
    exact (e ⟨x, hx⟩).2
  · rw [Finset.card_image_of_injective _ (Equiv.injective _)]; omega

theorem circ_good_card {n : ℕ} (L : Finset (Finset (Fin n))) (S S' : Finset (Fin n))
    (h : S.card = S'.card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => S.image σ.symm ∈ L)).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => S'.image σ.symm ∈ L)).card := by
  classical
  obtain ⟨τ, hτ⟩ := circ_transitive S S' h
  have key : ∀ σ : Equiv.Perm (Fin n), S'.image (τ * σ).symm = S.image σ.symm := by
    intro σ
    rw [← hτ, Finset.image_image]
    congr 1
    funext x
    simp [Equiv.Perm.mul_def]
  apply Finset.card_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [key]; exact hσ
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [← key]; simpa using hσ
  · intro σ _; simp
  · intro σ _; simp

theorem circ_double_count {n t : ℕ} (L : Finset (Finset (Fin n)))
    (hL : ∀ T ∈ L, T.card = t) :
    ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => S.image σ.symm ∈ L)).card =
    (Nat.factorial n) * L.card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ σ : Equiv.Perm (Fin n),
      (∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        if S.image σ.symm ∈ L then 1 else 0) = L.card := by
    intro σ
    rw [← Finset.card_filter]
    have heq : (Finset.powersetCard t (Finset.univ : Finset (Fin n))).filter
        (fun S => S.image σ.symm ∈ L) = L.image (fun T => T.image σ) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨-, hS⟩
        refine ⟨_, hS, ?_⟩
        rw [Finset.image_image]; simp
      · rintro ⟨T, hT, rfl⟩
        refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ σ.injective]; exact hL T hT
        · rw [Finset.image_image]; simpa using hT
    rw [heq, Finset.card_image_of_injective]
    intro A B hAB
    exact Finset.image_injective σ.injective hAB
  rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

/-- Real inequality behind the probabilistic method. -/
theorem circ_real_ineq (n : ℕ) (N θ A G : ℝ) (m : ℕ) (hθ : 0 < θ) (hθN : θ ≤ N) (hN2 : N ≤ 2 ^ n)
    (hA : 0 < A) (hG : G * N = A * θ) (hm : N * ((n : ℝ) + 1) / θ ≤ m) :
    N * (A - G) ^ m < A ^ m := by
  have hN : 0 < N := lt_of_lt_of_le hθ hθN
  have hx : G / A = θ / N := by
    field_simp; linarith
  set x := θ / N with hxdef
  have hx0 : 0 < x := div_pos hθ hN
  have hx1 : x ≤ 1 := (div_le_one hN).mpr hθN
  have hAG : A - G = A * (1 - x) := by
    rw [← hx]; field_simp
  rw [hAG, mul_pow]
  have h1 : (1 - x) ^ m ≤ Real.exp (-(x * m)) := by
    have hb : 1 - x ≤ Real.exp (-x) := by
      have := Real.add_one_le_exp (-x); linarith
    calc (1 - x) ^ m ≤ (Real.exp (-x)) ^ m := pow_le_pow_left₀ (by linarith) hb m
      _ = Real.exp (-(x * m)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hxm : (n : ℝ) + 1 ≤ x * m := by
    rw [hxdef]
    have : N * ((n : ℝ) + 1) / θ = ((n:ℝ) + 1) / x := by rw [hxdef]; field_simp
    rw [this, div_le_iff₀ hx0] at hm
    linarith
  have h2 : Real.exp (-(x * m)) ≤ Real.exp (-((n : ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
  have h3 : N ≤ Real.exp n := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    calc N ≤ 2 ^ n := hN2
      _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) he n
      _ = Real.exp n := by rw [← Real.exp_nat_mul]; ring_nf
  have h4 : N * (1 - x) ^ m < 1 := by
    calc N * (1 - x) ^ m ≤ Real.exp n * Real.exp (-((n : ℝ) + 1)) := by
          apply mul_le_mul h3 (h1.trans h2) (pow_nonneg (by linarith) _) (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hAm : 0 < A ^ m := pow_pos hA m
  calc N * (A ^ m * (1 - x) ^ m) = A ^ m * (N * (1 - x) ^ m) := by ring
    _ < A ^ m * 1 := by exact mul_lt_mul_of_pos_left h4 hAm
    _ = A ^ m := mul_one _

theorem circ_cover (n t k : ℕ) (ht : t ≤ n) (F : CNF (Fin n))
    (hv : ValidCNF Finset.univ F) (hw : Width k F) (hm : Monotone F)
    (hth : Threshold Finset.univ F t) (hpos : 0 < theta Finset.univ F t) :
    ∃ C : Circuit (Fin n), CircuitValid Finset.univ k C ∧ CircuitMonotone C ∧
      ComputesThreshold Finset.univ t C ∧ PermutationsOf F C ∧
      (C.length : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 1 *
        (Nat.choose n t : ℝ) / (theta Finset.univ F t : ℝ) := by
  classical
  set L := layer (Finset.univ : Finset (Fin n)) F t with hLdef
  set P := Finset.powersetCard t (Finset.univ : Finset (Fin n)) with hPdef
  have hL : ∀ T ∈ L, T.card = t := fun T hT => ((circ_mem_layer _ _ _ _).mp hT).2
  have hLP : L ⊆ P := by
    intro T hT
    rw [hPdef, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hL T hT⟩
  have hθdef : theta (Finset.univ : Finset (Fin n)) F t = L.card := rfl
  have hPcard : P.card = Nat.choose n t := by
    rw [hPdef, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let good : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun S =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => S.image σ.symm ∈ L)
  obtain ⟨S0, -, hS0⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := t) (by simpa using ht)
  set g := (good S0).card with hgdef
  have hgood : ∀ S ∈ P, (good S).card = g := by
    intro S hS
    rw [hPdef, Finset.mem_powersetCard] at hS
    exact circ_good_card L S S0 (by rw [hS.2, hS0])
  have hdc : Nat.choose n t * g = Nat.factorial n * L.card := by
    rw [← circ_double_count L hL, ← hPcard, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    exact (Finset.sum_congr rfl (fun S hS => hgood S hS)).symm
  have hgle : g ≤ Nat.factorial n := by
    rw [hgdef]
    calc (good S0).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.factorial n := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  set N := Nat.choose n t with hN
  set θ := L.card with hθ
  have hθpos : (0 : ℝ) < θ := by exact_mod_cast hpos
  have hθN : θ ≤ N := by rw [← hPcard]; exact Finset.card_le_card hLP
  set m := ⌈(N : ℝ) * ((n : ℝ) + 1) / θ⌉₊ with hmdef
  -- existence of a covering tuple
  have hexists : ∃ σv : Fin m → Equiv.Perm (Fin n), ∀ S ∈ P, ∃ i, σv i ∈ good S := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))) ⊆
        P.biUnion (fun S => Fintype.piFinset (fun _ : Fin m => Finset.univ \ good S)) := by
      intro σv _
      obtain ⟨S, hS, hall⟩ := hcon σv
      rw [Finset.mem_biUnion]
      refine ⟨S, hS, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hall i⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ S ∈ P, (Fintype.piFinset (fun _ : Fin m => Finset.univ \ good S)).card =
        (Nat.factorial n - g) ^ m := by
      intro S hS
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, hgood S hS]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, hPcard] at h1
    -- h1 : n! ^ m ≤ N * (n! - g) ^ m
    have hR : (N : ℝ) * ((Nat.factorial n : ℝ) - g) ^ m < (Nat.factorial n : ℝ) ^ m := by
      apply circ_real_ineq n N θ (Nat.factorial n) g m hθpos (by exact_mod_cast hθN)
      · have := Nat.choose_le_two_pow n t
        exact_mod_cast this
      · exact_mod_cast Nat.factorial_pos n
      · have : (N : ℝ) * g = (Nat.factorial n : ℝ) * θ := by exact_mod_cast hdc
        linarith
      · exact Nat.le_ceil _
    have h1R : ((Nat.factorial n : ℕ) : ℝ) ^ m ≤ (N : ℝ) * ((Nat.factorial n : ℝ) - g) ^ m := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast [Nat.cast_sub hgle] at this
      exact this
    linarith
  obtain ⟨σv, hσv⟩ := hexists
  refine ⟨List.ofFn (fun i => permuteCNF (σv i) F), ?_, ?_, ?_, ?_, ?_⟩
  · intro G hG
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hG
    exact ⟨(circ_perm_valid (σv i) F k hv hw hm).1, (circ_perm_valid (σv i) F k hv hw hm).2.1⟩
  · intro G hG
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hG
    exact (circ_perm_valid (σv i) F k hv hw hm).2.2
  · intro S _
    constructor
    · rintro ⟨G, hG, hSG⟩
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hG
      have := hth _ ((circ_mem_T_perm _ _ _).mp hSG)
      rwa [Finset.card_image_of_injective _ (σv i).symm.injective] at this
    · intro hS
      obtain ⟨S1, hS1, hS1c⟩ := Finset.exists_subset_card_eq hS
      have hS1P : S1 ∈ P := by
        rw [hPdef, Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hS1c⟩
      obtain ⟨i, hi⟩ := hσv S1 hS1P
      have hi' : S1.image (σv i).symm ∈ L := (Finset.mem_filter.mp hi).2
      have hT : S1 ∈ transversals Finset.univ (permuteCNF (σv i) F) :=
        (circ_mem_T_perm _ _ _).mpr ((circ_mem_layer _ _ _ _).mp hi').1
      refine ⟨permuteCNF (σv i) F, (List.mem_ofFn' _ _).mpr ⟨i, rfl⟩, ?_⟩
      exact circ_T_mono _ (circ_perm_valid (σv i) F k hv hw hm).2.2 S1 S hT hS1
  · intro G hG
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hG
    exact ⟨σv i, rfl⟩
  · rw [List.length_ofFn]
    have hx : (1 : ℝ) ≤ (N : ℝ) * ((n : ℝ) + 1) / θ := by
      rw [le_div_iff₀ hθpos]
      have : (θ : ℝ) ≤ N := by exact_mod_cast hθN
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (N : ℝ) * ((n : ℝ) + 1) / θ)
    have : (2 : ℝ) * ((n : ℝ) + 1) ^ 1 * (N : ℝ) / θ = 2 * ((N : ℝ) * ((n : ℝ) + 1) / θ) := by
      ring
    rw [hθdef, this]
    linarith

end MajorityDepthThree.Exact.CIRCAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.CIRCAux

theorem solution  :
    ∃ constant : ℝ, 0 < constant ∧ ∃ degree : ℕ,
    ∀ (n t k : ℕ), 1 ≤ n → 1 ≤ k → t ≤ n →
    (∀ F : CNF (Fin n), ValidCNF Finset.univ F → Width k F → Monotone F →
      Threshold Finset.univ F t → 0 < theta Finset.univ F t →
      ∃ C : Circuit (Fin n), CircuitValid Finset.univ k C ∧ CircuitMonotone C ∧
        ComputesThreshold Finset.univ t C ∧ PermutationsOf F C ∧
        (C.length : ℝ) ≤ constant * ((n : ℝ) + 1)^degree *
          (Nat.choose n t : ℝ) / (theta Finset.univ F t : ℝ)) ∧
    (∀ F : CNF (Fin n), Extremal Finset.univ F t k → Monotone F →
      ∃ C : Circuit (Fin n), CircuitValid Finset.univ k C ∧ CircuitMonotone C ∧
        ComputesThreshold Finset.univ t C ∧ PermutationsOf F C ∧
        (C.length : ℝ) ≤ constant * ((n : ℝ) + 1)^degree *
          (Nat.choose n t : ℝ) / (thetaMax (Finset.univ : Finset (Fin n)) t k : ℝ)) := by
  refine ⟨2, by norm_num, 1, ?_⟩
  intro n t k _ hk ht
  refine ⟨fun F hv hw hm hth hpos => circ_cover n t k ht F hv hw hm hth hpos, ?_⟩
  intro F hext hm
  obtain ⟨hv, hw, hth, heq⟩ := hext
  have hpos : 0 < theta Finset.univ F t := by
    rw [heq]; exact circ_thetaMax_pos n t k hk ht
  rw [← heq]
  exact circ_cover n t k ht F hv hw hm hth hpos
