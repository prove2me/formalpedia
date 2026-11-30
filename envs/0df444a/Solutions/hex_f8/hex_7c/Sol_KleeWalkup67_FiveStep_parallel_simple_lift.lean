-- Prove2me | solution 1 for KleeWalkup67.FiveStep.parallel_simple_lift
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-27T10:38:27.201818+00:00
-- url     : https://prove2.me/submissions/0cc18dc8-cfa3-4dbb-98ce-9cdc6f5385c4

import Mathlib
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Definitions.hex_9e.hex_f5.Def_ActiveConstraints
import Definitions.hex_8d.hex_d4.Def_Vertex
import Definitions.hex_22.hex_c5.Def_BasicSolution
import Theorems.hex_7d.hex_1d.Thm_LinearOptimization_lp_vertex_extreme_bfs_equiv
import Theorems.hex_12.hex_ef.Thm_Hirsch_vertex_tight_rows_span

/- The tight-row and basic-feasible-solution facts below are adapted from the public
   Prove2Me solutions to Klee--Walkup Proposition 4.1 and Hirsch.graph_connected_general. -/
open scoped RealInnerProductSpace
open Hirsch KleeWalkup67.FiveStep LinearOptimization
namespace FivePerturbFacts
variable {d n : ℕ}

noncomputable def tightFinset {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin d)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ⟪a i, z⟫ = b i)

lemma mem_tightFinset {d n : ℕ} {a : Fin n → EuclideanSpace ℝ (Fin d)}
    {b : Fin n → ℝ} {z : EuclideanSpace ℝ (Fin d)} {i : Fin n} :
    i ∈ tightFinset a b z ↔ ⟪a i, z⟫ = b i := by
  classical
  simp [tightFinset]

lemma coe_tightFinset {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (tightFinset a b z : Set (Fin n)) = TightSet a b z := by
  ext i
  simp [mem_tightFinset, TightSet]

lemma card_tightFinset_eq_ncard {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    (tightFinset a b z).card = (TightSet a b z).ncard := by
  rw [← coe_tightFinset, Set.ncard_coe_finset]

lemma hpoly_convex {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have h1 := hx i
  have h2 := hy i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have e1 : s * ⟪a i, x⟫ ≤ s * b i := mul_le_mul_of_nonneg_left h1 hs
  have e2 : t * ⟪a i, y⟫ ≤ t * b i := mul_le_mul_of_nonneg_left h2 ht
  have e3 : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
  linarith

lemma faceOf_convex {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : Convex ℝ (faceOf a b I) := by
  intro x hx y hy s t hs ht hst
  refine ⟨hpoly_convex a b hx.1 hy.1 hs ht hst, ?_⟩
  intro i hi
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.2 i hi, hy.2 i hi,
    ← add_mul, hst, one_mul]

lemma isExtreme_faceOf {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : IsExtreme ℝ (Hirsch.Hpoly a b) (faceOf a b I) := by
  refine ⟨fun _ hz => hz.1, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ z hz ⟨p, q, hp, hq, hpq, hcomb⟩
  refine ⟨hx₁, ?_⟩
  intro i hi
  have hzi : ⟪a i, z⟫ = b i := hz.2 i hi
  have h1 : ⟪a i, x₁⟫ ≤ b i := hx₁ i
  have h2 : ⟪a i, x₂⟫ ≤ b i := hx₂ i
  have hlin : p * ⟪a i, x₁⟫ + q * ⟪a i, x₂⟫ = b i := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb, hzi]
  by_contra hne1
  have hlt1 : ⟪a i, x₁⟫ < b i := lt_of_le_of_ne h1 hne1
  have hm1 : p * ⟪a i, x₁⟫ < p * b i := mul_lt_mul_of_pos_left hlt1 hp
  have hm2 : q * ⟪a i, x₂⟫ ≤ q * b i := mul_le_mul_of_nonneg_left h2 hq.le
  have hm3 : p * b i + q * b i = b i := by rw [← add_mul, hpq, one_mul]
  linarith

lemma adj_right_mem_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    {a b : E} (h : Hirsch.Adj P a b) : b ∈ Set.extremePoints ℝ P := by
  have hb : b ∈ Set.extremePoints ℝ (segment ℝ a b) := by
    refine ⟨right_mem_segment ℝ a b, ?_⟩
    rintro x hx y hy ⟨p, q, hp, hq, hpq, hxy⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h.1)
    rw [segment_eq_image'] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    have hb' : b = a + (1 : ℝ) • (b - a) := by module
    have hcomb : p • (a + s • (b - a)) + q • (a + t • (b - a))
        = a + (p * s + q * t) • (b - a) := by
      calc p • (a + s • (b - a)) + q • (a + t • (b - a))
          = (p + q) • a + (p * s + q * t) • (b - a) := by module
        _ = a + (p * s + q * t) • (b - a) := by rw [hpq]; module
    have hb2 : a + (p * s + q * t) • (b - a) = b := by rw [← hcomb]; exact hxy
    have hco : p * s + q * t = 1 := by
      have h3 : ((p * s + q * t) - 1) • (b - a) = 0 := by
        have e1 : ((p * s + q * t) - 1) • (b - a)
            = (a + (p * s + q * t) • (b - a)) - (a + (1 : ℝ) • (b - a)) := by module
        rw [e1, hb2, ← hb', sub_self]
      rcases smul_eq_zero.mp h3 with h4 | h4
      · linarith [sub_eq_zero.mp h4]
      · exact absurd h4 hba
    have hs1 : s = 1 := by
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    rw [hs1]
    module
  have hex := h.2.extremePoints_eq (𝕜 := ℝ)
  rw [hex] at hb
  exact hb.2

lemma step_into_hpoly {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {v u : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Hirsch.Hpoly a b)
    (hu : ∀ i ∈ tightFinset a b v, ⟪a i, u⟫ ≤ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → v + ε • u ∈ Hirsch.Hpoly a b := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < ⟪a i, u⟫)
  have hS_pos : ∀ i ∈ S, 0 < (b i - ⟪a i, v⟫) / ⟪a i, u⟫ := by
    intro i hi
    have hiu : 0 < ⟪a i, u⟫ := (Finset.mem_filter.mp hi).2
    have hnot : i ∉ tightFinset a b v := fun hm => by linarith [hu i hm]
    have hne : ⟪a i, v⟫ ≠ b i := by rwa [mem_tightFinset] at hnot
    have hlt : ⟪a i, v⟫ < b i := lt_of_le_of_ne (hv i) hne
    exact div_pos (sub_pos.mpr hlt) hiu
  by_cases hSne : S.Nonempty
  · let ε₀ : ℝ := S.inf' hSne (fun i => (b i - ⟪a i, v⟫) / ⟪a i, u⟫)
    have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hSne).mpr hS_pos
    refine ⟨ε₀, hε₀, ?_⟩
    intro ε hε_pos hε_le i
    rw [inner_add_right, real_inner_smul_right]
    rcases lt_or_ge 0 ⟪a i, u⟫ with hpos | hnonpos
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      have h1 : ε ≤ (b i - ⟪a i, v⟫) / ⟪a i, u⟫ := hε_le.trans (Finset.inf'_le _ hiS)
      have h2 : ε * ⟪a i, u⟫ ≤ b i - ⟪a i, v⟫ := (le_div_iff₀ hpos).mp h1
      linarith
    · have hmul : ε * ⟪a i, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hnonpos
      linarith [hv i]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro ε hε_pos _ i
    rw [inner_add_right, real_inner_smul_right]
    have hnonpos : ⟪a i, u⟫ ≤ 0 := by
      by_contra hlt
      push Not at hlt
      exact hSne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
    have hmul : ε * ⟪a i, u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hnonpos
    linarith [hv i]

noncomputable def tightLinearMap {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (tightFinset a b v → ℝ) where
  toFun w i := ⟪a i.1, w⟫
  map_add' x y := by ext i; simp [inner_add_right]
  map_smul' r x := by ext i; simp [real_inner_smul_right]

noncomputable def tightEquiv {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcard : (TightSet a b v).ncard = d) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (tightFinset a b v → ℝ) := by
  let f := tightLinearMap a b v
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : x - y = 0 := by
      refine Hirsch.vertex_tight_rows_span d n a b v hv (x - y) ?_
      intro j hj
      have hfj := congr_fun hxy ⟨j, mem_tightFinset.mpr hj⟩
      dsimp [f, tightLinearMap] at hfj
      rw [inner_sub_right, hfj, sub_self]
    exact sub_eq_zero.mp h0
  have hcard_fin : (tightFinset a b v).card = d := by
    rw [card_tightFinset_eq_ncard, hcard]
  have hfr_dom : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have hfr_cod : Module.finrank ℝ (tightFinset a b v → ℝ) = d := by
    simp [hcard_fin]
  have hker : Module.finrank ℝ (LinearMap.ker f) = 0 :=
    Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj)
  have hrng : Module.finrank ℝ (LinearMap.range f) =
      Module.finrank ℝ (tightFinset a b v → ℝ) := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    omega
  have hsurj : Function.Surjective f :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrng)
  exact LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

def zeroOnSubmodule {n : ℕ} (T J : Finset (Fin n)) : Submodule ℝ (T → ℝ) where
  carrier := {f | ∀ i : T, i.1 ∈ J → f i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ hf i hi := by simp [hf i hi]

noncomputable def zeroOnEquivSdiff {n : ℕ} (T J : Finset (Fin n)) :
    zeroOnSubmodule T J ≃ₗ[ℝ] ((T \ J : Finset (Fin n)) → ℝ) := by
  classical
  refine
    { toFun := fun f k => f.1 ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩
      invFun := fun g =>
        ⟨fun i => if hi : i.1 ∈ J then 0 else g ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩,
          fun i hi => dif_pos hi⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    ext i
    by_cases hi : i.1 ∈ J
    · simp [hi, f.2 i hi]
    · simp [hi]
  · intro g
    ext k
    have hk : k.1 ∉ J := (Finset.mem_sdiff.mp k.2).2
    simp [hk]

lemma finrank_zeroOn_comap {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcard : (TightSet a b v).ncard = d)
    (J : Finset (Fin n)) (hJT : J ⊆ tightFinset a b v) :
    Module.finrank ℝ ((zeroOnSubmodule (tightFinset a b v) J).comap
      (tightEquiv a b hv hcard).toLinearMap) = d - J.card := by
  classical
  let E := tightEquiv a b hv hcard
  let M := zeroOnSubmodule (tightFinset a b v) J
  let e1 : M.comap E.toLinearMap ≃ₗ[ℝ] M :=
    { toFun := fun x => ⟨E x.1, x.2⟩
      invFun := fun y => ⟨E.symm y.1, by simp [M, y.2]⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by ext; simp
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  change Module.finrank ℝ (M.comap E.toLinearMap) = d - J.card
  rw [e1.finrank_eq, (zeroOnEquivSdiff (tightFinset a b v) J).finrank_eq,
    Module.finrank_pi, Fintype.card_coe]
  have hcard_T : (tightFinset a b v).card = d := by
    rw [card_tightFinset_eq_ncard, hcard]
  have h := Finset.card_sdiff_add_card_eq_card hJT
  omega

lemma finrank_span_singleton_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
  let f : ℝ →ₗ[ℝ] E :=
    { toFun := fun t => t • v
      map_add' := fun s t => add_smul s t v
      map_smul' := fun r t => by simp [mul_smul] }
  have hle : (ℝ ∙ v) ≤ LinearMap.range f := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨1, one_smul ℝ v⟩
  calc Module.finrank ℝ (ℝ ∙ v)
      ≤ Module.finrank ℝ (LinearMap.range f) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le f
    _ = 1 := Module.finrank_self ℝ

lemma adj_inter_tightFinset_card {d n : ℕ} (hd : 1 ≤ d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b))
    (hcard_u : (TightSet a b u).ncard = d)
    (hadj : Hirsch.Adj (Hirsch.Hpoly a b) u v) :
    (tightFinset a b u ∩ tightFinset a b v).card = d - 1 := by
  classical
  have hTu : (tightFinset a b u).card = d := by
    rw [card_tightFinset_eq_ncard, hcard_u]
  have hle : (tightFinset a b u ∩ tightFinset a b v).card ≤ d - 1 := by
    by_contra hgt
    push Not at hgt
    have hge : (tightFinset a b u).card ≤ (tightFinset a b u ∩ tightFinset a b v).card := by omega
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hge
    have hsub : tightFinset a b u ⊆ tightFinset a b v := by
      rw [← heq]
      exact Finset.inter_subset_right
    have hv_eq_u : v - u = 0 := by
      refine Hirsch.vertex_tight_rows_span d n a b u hu (v - u) ?_
      intro j hj
      have hjv : ⟪a j, v⟫ = b j := mem_tightFinset.mp (hsub (mem_tightFinset.mpr hj))
      rw [inner_sub_right, hjv, hj, sub_self]
    exact hadj.1 (sub_eq_zero.mp hv_eq_u).symm
  have hge : d - 1 ≤ (tightFinset a b u ∩ tightFinset a b v).card := by
    by_contra hlt
    push Not at hlt
    let J := tightFinset a b u ∩ tightFinset a b v
    have hJU : J ⊆ tightFinset a b u := Finset.inter_subset_left
    let E := tightEquiv a b hu hcard_u
    let N := (zeroOnSubmodule (tightFinset a b u) J).comap E.toLinearMap
    have hfrN : Module.finrank ℝ N = d - J.card :=
      finrank_zeroOn_comap a b hu hcard_u J hJU
    have hfrN_ge2 : 2 ≤ Module.finrank ℝ N := by
      rw [hfrN]
      dsimp [J]
      omega
    have hfrL : Module.finrank ℝ (ℝ ∙ (v - u)) ≤ 1 := finrank_span_singleton_le_one (v - u)
    have hnot_le : ¬ (N ≤ (ℝ ∙ (v - u))) := by
      intro hle'
      have := Submodule.finrank_mono hle'
      omega
    obtain ⟨e, heN, he_not⟩ : ∃ e ∈ N, e ∉ (ℝ ∙ (v - u)) := by
      by_contra hall
      push Not at hall
      exact hnot_le hall
    let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hm_seg : m ∈ segment ℝ u v :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_P : m ∈ Hirsch.Hpoly a b :=
      hpoly_convex a b hu.1 hv.1 (by norm_num) (by norm_num) (by norm_num)
    have hTm : tightFinset a b m = J := by
      ext i
      simp only [mem_tightFinset, J, Finset.mem_inter]
      have h1 : ⟪a i, u⟫ ≤ b i := hu.1 i
      have h2 : ⟪a i, v⟫ ≤ b i := hv.1 i
      have hexp : ⟪a i, m⟫ = (1 / 2 : ℝ) * ⟪a i, u⟫ + (1 / 2 : ℝ) * ⟪a i, v⟫ := by
        dsimp [m]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [hexp]
      constructor
      · intro hm_eq
        constructor <;> linarith
      · rintro ⟨hu_eq, hv_eq⟩
        linarith
    have he_zero : ∀ i ∈ tightFinset a b m, ⟪a i, e⟫ = 0 := by
      rw [hTm]
      intro i hi
      exact heN ⟨i, hJU hi⟩ hi
    have hne_zero : ∀ i ∈ tightFinset a b m, ⟪a i, -e⟫ ≤ 0 := by
      intro i hi
      rw [inner_neg_right, he_zero i hi, neg_zero]
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := step_into_hpoly a b hm_P (fun i hi => (he_zero i hi).le)
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := step_into_hpoly a b hm_P hne_zero
    let ε := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
    have hz_pos : m + ε • e ∈ Hirsch.Hpoly a b := hε₁ ε hε_pos (min_le_left _ _)
    have hz_neg : m + ε • (-e) ∈ Hirsch.Hpoly a b := hε₂ ε hε_pos (min_le_right _ _)
    have hm_open : m ∈ openSegment ℝ (m + ε • e) (m + ε • (-e)) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have hz_seg : m + ε • e ∈ segment ℝ u v :=
      hadj.2.2 hz_pos hz_neg hm_seg hm_open
    rw [segment_eq_image'] at hz_seg
    obtain ⟨t, _, htz⟩ := hz_seg
    dsimp only at htz
    have hrel : ε • e = (t - 1 / 2) • (v - u) := by
      calc ε • e
          = (m + ε • e) - m := by module
        _ = (u + t • (v - u)) - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) := by rw [← htz]
        _ = (t - 1 / 2) • (v - u) := by module
    have he_mem : e ∈ (ℝ ∙ (v - u)) := by
      have h1 : (t - 1 / 2) • (v - u) ∈ (ℝ ∙ (v - u)) :=
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      rw [← hrel] at h1
      have h2 := Submodule.smul_mem (ℝ ∙ (v - u)) ε⁻¹ h1
      rwa [inv_smul_smul₀ (ne_of_gt hε_pos)] at h2
    exact he_not he_mem
  omega

def constrOf (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Fin n → LinearConstraint d :=
  fun i => ⟨fun j => a i j, b i, .le⟩

noncomputable def eqv (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin d → ℝ)

theorem eqv_apply (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : eqv d x j = x j := rfl

theorem inner_eq_dotProduct (a x : EuclideanSpace ℝ (Fin d)) :
    ⟪a, x⟫ = (fun j => a j) ⬝ᵥ (eqv d x) := by
  simp [PiLp.inner_apply, dotProduct, eqv_apply, mul_comm]

theorem image_hpoly (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    (eqv d) '' (Hpoly a b) = constraintSet (constrOf a b) := by
  apply Set.eq_of_subset_of_subset
  · rintro y ⟨x, hx, rfl⟩ i
    have := hx i
    simpa [constrOf, LinearConstraint.IsSatisfiedAt, ← inner_eq_dotProduct] using this
  · intro y hy
    refine ⟨(eqv d).symm y, fun i => ?_, (eqv d).apply_symm_apply y⟩
    have := hy i
    simp only [constrOf, LinearConstraint.IsSatisfiedAt] at this
    have hrw : ⟪a i, (eqv d).symm y⟫ = (fun j => a i j) ⬝ᵥ y := by
      rw [inner_eq_dotProduct, (eqv d).apply_symm_apply]
    rw [hrw]
    exact this

theorem hpoly_closed (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    IsClosed (Hpoly a b) := by
  have : Hpoly a b = ⋂ i, {x : EuclideanSpace ℝ (Fin d) | ⟪a i, x⟫ ≤ b i} := by
    ext x; simp [Hpoly, Set.mem_iInter]
  rw [this]
  refine isClosed_iInter fun i => ?_
  exact isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem hpoly_compact (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hbd : Bornology.IsBounded (Hpoly a b)) : IsCompact (Hpoly a b) :=
  Metric.isCompact_of_isClosed_isBounded (hpoly_closed a b) hbd

theorem exists_strict_functional (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Set.extremePoints ℝ (Hpoly a b)) :
    ∃ g : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, ∀ y ∈ Hpoly a b, y ≠ u → g u < g y := by
  classical
  have hCne : (constraintSet (constrOf a b)).Nonempty := by
    rw [← image_hpoly a b]; exact ⟨eqv d u, u, hu.1, rfl⟩
  have humem : eqv d u ∈ constraintSet (constrOf a b) := by
    rw [← image_hpoly a b]; exact ⟨u, hu.1, rfl⟩
  have huext : eqv d u ∈ Set.extremePoints ℝ (constraintSet (constrOf a b)) := by
    rw [← image_hpoly a b, ← image_extremePoints (eqv d) (Hpoly a b)]
    exact ⟨u, hu, rfl⟩
  obtain ⟨-, c, hc⟩ :=
    ((lp_vertex_extreme_bfs_equiv (constrOf a b) (eqv d u) hCne humem).out 1 0).mp huext
  let g0 : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => c ⬝ᵥ y
      map_add' := fun x y => by simp [dotProduct_add]
      map_smul' := fun r x => by simp [dotProduct_smul] }
  refine ⟨g0.comp (eqv d).toLinearMap, ?_⟩
  intro y hy hyu
  have hymem : eqv d y ∈ constraintSet (constrOf a b) := by
    rw [← image_hpoly a b]; exact ⟨y, hy, rfl⟩
  exact hc _ hymem (fun h => hyu ((eqv d).injective h))

theorem exists_active_basis_indep (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Set.extremePoints ℝ (Hpoly a b)) :
    ∃ s : Finset (Fin n), s.card = d ∧ (∀ i ∈ s, ⟪a i, u⟫ = b i) ∧
      LinearIndependent ℝ (fun i : s => a i.1) := by
  classical
  have hCne : (constraintSet (constrOf a b)).Nonempty := by
    rw [← image_hpoly a b]; exact ⟨eqv d u, u, hu.1, rfl⟩
  have humem : eqv d u ∈ constraintSet (constrOf a b) := by
    rw [← image_hpoly a b]; exact ⟨u, hu.1, rfl⟩
  have huext : eqv d u ∈ Set.extremePoints ℝ (constraintSet (constrOf a b)) := by
    rw [← image_hpoly a b, ← image_extremePoints (eqv d) (Hpoly a b)]
    exact ⟨u, hu, rfl⟩
  obtain ⟨⟨-, s, hcard, hact, hindep⟩, -⟩ :=
    ((lp_vertex_extreme_bfs_equiv (constrOf a b) (eqv d u) hCne humem).out 1 2).mp huext
  refine ⟨s, hcard, ?_, ?_⟩
  · intro i hi
    have := hact i hi
    simp only [LinearConstraint.IsActiveAt, constrOf] at this
    rw [inner_eq_dotProduct]
    exact this
  · have h1 : LinearIndependent ℝ (fun i : s => (constrOf a b i.1).a) := hindep
    have h2 := h1.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
      (LinearMap.ker_eq_bot_of_injective (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective)
    exact h2

theorem extreme_of_indep_tight (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Hpoly a b) {s : Finset (Fin n)}
    (hst : ∀ i ∈ s, ⟪a i, x⟫ = b i) (hind : LinearIndependent ℝ (fun i : s => a i.1))
    (hcard : s.card = d) : x ∈ Set.extremePoints ℝ (Hpoly a b) := by
  classical
  have hspan : Submodule.span ℝ (Set.range (fun i : s => a i.1)) = ⊤ := by
    have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : s => a i.1))) = d := by
      rw [finrank_span_eq_card hind]; simp [hcard]
    exact Submodule.eq_top_of_finrank_eq (by rw [hfr]; simp)
  refine ⟨hx, ?_⟩
  rintro x₁ hx₁ x₂ hx₂ ⟨p, q, hp, hq, hpq, hsum⟩
  -- every tight inequality is tight at both endpoints
  have htight : ∀ i ∈ s, ⟪a i, x₁⟫ = b i := by
    intro i hi
    have h1 : ⟪a i, x₁⟫ ≤ b i := hx₁ i
    have h2 : ⟪a i, x₂⟫ ≤ b i := hx₂ i
    have h3 : p * ⟪a i, x₁⟫ + q * ⟪a i, x₂⟫ = b i := by
      have := hst i hi
      rw [← this, ← hsum, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hz : p * (b i - ⟪a i, x₁⟫) + q * (b i - ⟪a i, x₂⟫) = 0 := by
      linear_combination (b i) * hpq - h3
    have hn1 : 0 ≤ p * (b i - ⟪a i, x₁⟫) := mul_nonneg hp.le (by linarith)
    have hn2 : 0 ≤ q * (b i - ⟪a i, x₂⟫) := mul_nonneg hq.le (by linarith)
    have : p * (b i - ⟪a i, x₁⟫) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (ne_of_gt hp)
    · linarith
  -- so the difference is orthogonal to everything
  have hzero : ∀ w : EuclideanSpace ℝ (Fin d), ⟪w, x₁ - x⟫ = 0 := by
    intro w
    have hw : w ∈ Submodule.span ℝ (Set.range (fun i : s => a i.1)) := by rw [hspan]; trivial
    induction hw using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        show ⟪a i.1, x₁ - x⟫ = 0
        rw [inner_sub_right, htight i.1 i.2, hst i.1 i.2, sub_self]
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz]; ring
    | smul c y _ hy => rw [real_inner_smul_left, hy]; ring
  have := hzero (x₁ - x)
  rw [real_inner_self_eq_norm_sq] at this
  have hn : ‖x₁ - x‖ = 0 := by nlinarith [norm_nonneg (x₁ - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem mem_segment_of_mem_line {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E)
    {u w p : E} (hu : u ∈ Set.extremePoints ℝ P) (hw : w ∈ Set.extremePoints ℝ P)
    (hpP : p ∈ P) (huw : u ≠ w) {r : ℝ} (hp : p = u + r • (w - u)) :
    p ∈ segment ℝ u w := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · -- `u` lies strictly between `p` and `w`
    have hden : (0:ℝ) < 1 - r := by linarith
    have hmem : u ∈ openSegment ℝ p w := by
      refine ⟨1 / (1 - r), -r / (1 - r), div_pos one_pos hden,
        div_pos (by linarith) hden, by field_simp; try ring, ?_⟩
      rw [hp]
      match_scalars <;> (field_simp; try ring)
    have hpu : p = u := hu.2 hpP hw.1 hmem
    rw [hpu]
    exact left_mem_segment ℝ u w
  · rw [hp, hr]
    simp only [zero_smul, add_zero]
    exact left_mem_segment ℝ u w
  rcases le_or_gt r 1 with hr1 | hr1
  · exact ⟨1 - r, r, by linarith, le_of_lt hr, by ring,
      by rw [hp]; match_scalars <;> ring⟩
  · -- `w` lies strictly between `u` and `p`
    exfalso
    have hrpos : (0:ℝ) < r := by linarith
    have hmem : w ∈ openSegment ℝ u p := by
      refine ⟨(r - 1) / r, 1 / r, div_pos (by linarith) hrpos, div_pos one_pos hrpos,
        by field_simp; try ring, ?_⟩
      rw [hp]
      match_scalars <;> (field_simp; try ring)
    exact huw (hw.2 hu.1 hpP hmem)

end FivePerturbFacts


open scoped RealInnerProductSpace
open Hirsch KleeWalkup67.FiveStep FivePerturbFacts Filter Topology
namespace FiveDeform

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d n : ℕ}

def basisSets (a : Fin n → E d) := {s : Finset (Fin n) //
  s.card = d ∧ LinearIndependent ℝ (fun i : s => a i.val)}

instance (a : Fin n → E d) : Finite (basisSets a) := by
  unfold basisSets
  infer_instance

noncomputable def rows (a : Fin n → E d) (s : basisSets a) : E d ≃ₗ[ℝ] (s.val → ℝ) := by
  let g : E d →ₗ[ℝ] (s.val → ℝ) :=
    { toFun := fun x i => ⟪a i.val, x⟫
      map_add' := fun x y => by ext i; simp [inner_add_right]
      map_smul' := fun r x => by ext i; simp [real_inner_smul_right] }
  have hspan : Submodule.span ℝ (Set.range fun i : s.val => a i.val) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card s.property.2]
    simp [s.property.1, E]
  have inj : Function.Injective g := by
    intro x y h
    have zo : ∀ v : E d, ⟪v, x-y⟫ = 0 := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range fun i : s.val => a i.val) := by rw [hspan]; trivial
      induction hv using Submodule.span_induction with
      | mem v hv =>
          obtain ⟨i, rfl⟩ := hv
          exact (inner_sub_right ..).trans (sub_eq_zero.mpr (congr_fun h i))
      | zero => simp
      | add v w _ _ hv hw => simp [inner_add_left,hv,hw]
      | smul r v _ hv => simp [real_inner_smul_left,hv]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (zo (x-y)))
  apply LinearEquiv.ofBijective g
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [E,s.property.1])).mp inj⟩

theorem rows_apply (a : Fin n → E d) (s : basisSets a) (x : E d) (i : s.val) :
    rows a s x i = ⟪a i.val, x⟫ := rfl

noncomputable def corner (a : Fin n → E d) (s : basisSets a) :
    (Fin n → ℝ) →ₗ[ℝ] E d :=
  (rows a s).symm.toLinearMap.comp (LinearMap.pi fun i : s.val => LinearMap.proj i.val)

theorem corner_tight (a : Fin n → E d) (s : basisSets a) (b : Fin n → ℝ) (i : s.val) :
    ⟪a i.val, corner a s b⟫ = b i.val := by
  change rows a s ((rows a s).symm fun j => b j.val) i = _
  rw [LinearEquiv.apply_symm_apply]

theorem corner_eq_of_tight (a : Fin n → E d) (s : basisSets a) (b : Fin n → ℝ) {x : E d}
    (h : ∀ i ∈ s.val, ⟪a i, x⟫ = b i) : corner a s b = x := by
  apply (rows a s).injective
  funext i
  rw [rows_apply,rows_apply,corner_tight,h i.val i.property]

theorem exists_corner (a : Fin n → E d) (b : Fin n → ℝ) {x : E d}
    (hx : x ∈ (Hpoly a b).extremePoints ℝ) : ∃ s : basisSets a, corner a s b = x := by
  obtain ⟨s,hs,ht,hl⟩ := exists_active_basis_indep a b hx
  exact ⟨⟨s,hs,hl⟩,corner_eq_of_tight a ⟨s,hs,hl⟩ b ht⟩

theorem extreme_corner (a : Fin n → E d) (s : basisSets a) (b : Fin n → ℝ)
    (hx : corner a s b ∈ Hpoly a b) : corner a s b ∈ (Hpoly a b).extremePoints ℝ :=
  extreme_of_indep_tight a b hx (fun i hi => corner_tight a s b ⟨i,hi⟩)
    s.property.2 s.property.1

abbrev exceptions (a : Fin n → E d) := (s : basisSets a) × {i : Fin n // i ∉ s.val}

noncomputable def residual (a : Fin n → E d) (p : exceptions a) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ((innerₛₗ ℝ (a p.2.val)).comp (corner a p.1)) - LinearMap.proj p.2.val

theorem residual_apply (a : Fin n → E d) (p : exceptions a) (b : Fin n → ℝ) :
    residual a p b = ⟪a p.2.val,corner a p.1 b⟫ - b p.2.val := rfl

theorem residual_ne (a : Fin n → E d) (p : exceptions a) : residual a p ≠ 0 := by
  classical
  let e : Fin n → ℝ := Pi.single p.2.val 1
  have hc : corner a p.1 e = 0 := by
    apply corner_eq_of_tight
    intro i hi
    have hne : i ≠ p.2.val := fun h => p.2.property (h ▸ hi)
    simp [e,Pi.single_eq_of_ne hne]
  intro h
  have hz : residual a p e = 0 := by rw [h]; rfl
  simpa [residual_apply,hc,e] using hz

def regular (a : Fin n → E d) (b : Fin n → ℝ) : Prop := ∀ p : exceptions a, residual a p b ≠ 0

theorem dense_regular (a : Fin n → E d) : Dense {b | regular a b} := by
  classical
  let C := fun p : exceptions a => ((LinearMap.ker (residual a p) : Set (Fin n → ℝ)))ᶜ
  have hC : ∀ p, Dense (C p) := by
    intro p
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra h
    have htop := (LinearMap.ker (residual a p)).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h)
    exact residual_ne a p (LinearMap.ker_eq_top.mp htop)
  have ho : ∀ p, IsOpen (C p) := fun p => (LinearMap.ker (residual a p)).closed_of_finiteDimensional.isOpen_compl
  have hi := dense_iInter_of_isOpen ho hC
  convert hi using 1
  ext b
  simp [regular,C]

theorem tight_regular (a : Fin n → E d) {b : Fin n → ℝ} (hr : regular a b)
    (s : basisSets a) : tightFinset a b (corner a s b) = s.val := by
  ext i
  rw [mem_tightFinset]
  constructor
  · intro he
    by_contra hn
    exact hr ⟨s,i,hn⟩ (sub_eq_zero.mpr he)
  · exact fun hi => corner_tight a s b ⟨i,hi⟩

theorem regular_simple (a : Fin n → E d) {b : Fin n → ℝ} (hr : regular a b)
    (hne : ((Hpoly a b).extremePoints ℝ).Nonempty) : IsSimple a b := by
  refine ⟨hne,fun x hx => ?_⟩
  obtain ⟨s,rfl⟩ := exists_corner a b hx
  rw [← card_tightFinset_eq_ncard,tight_regular a hr,s.property.1]

/-- A regular vector of larger right-hand sides occurs in every neighbourhood of b. -/
theorem choose_rhs (a : Fin n → E d) (b : Fin n → ℝ) (U : Set (Fin n → ℝ)) (hU : U ∈ 𝓝 b) :
    ∃ b' ∈ U, (∀ i, b i < b' i) ∧ regular a b' := by
  obtain ⟨V,hVU,hVo,hb⟩ := mem_nhds_iff.mp hU
  let W : Set (Fin n → ℝ) := {z | ∀ i, b i < z i}
  have hWo : IsOpen W := by
    have e : W = ⋂ i, {z : Fin n → ℝ | b i < z i} := by ext z; simp [W]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  let shift := fun (r : ℝ) (i : Fin n) => b i + r
  have hc : Continuous shift := continuous_pi fun _ => continuous_const.add continuous_id
  have hb0 : shift 0 ∈ V := by simpa [shift] using hb
  have hV : ∀ᶠ r in 𝓝[>] (0 : ℝ), shift r ∈ V :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hVo.mem_nhds hb0)
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hrp⟩ := (hV.and hp).exists
  have hn : (V ∩ W).Nonempty := ⟨shift r,hr,fun i => by change b i < b i+r; linarith⟩
  obtain ⟨b',hb'V,hr'⟩ := (dense_iff_inter_open.mp (dense_regular a)) (V ∩ W) (hVo.inter hWo) hn
  exact ⟨b',hVU hb'V.1,hb'V.2,hr'⟩

theorem strict_center (a : Fin n → E d) (b : Fin n → ℝ) (hF : IsFacetPresentation a b) :
    ∃ z : E d, ∀ i, ⟪a i,z⟫ < b i := by
  obtain ⟨z,hz⟩ := hF.1
  refine ⟨z,fun i => ?_⟩
  have hle := (interior_subset hz : z ∈ Hpoly a b) i
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨v,-,hv⟩ := hF.2 i
  let line := fun t : ℝ => z + t • (v-z)
  have hc : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hz0 : line 0 ∈ interior (Hpoly a b) := by simpa [line] using hz
  have hV : ∀ᶠ r in 𝓝[>] (0 : ℝ), line r ∈ Hpoly a b :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (mem_interior_iff_mem_nhds.mp hz0)
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hrp⟩ := (hV.and hp).exists
  have hbad := hr i
  change ⟪a i,z + r • (v-z)⟫ ≤ b i at hbad
  rw [inner_add_right,real_inner_smul_right,inner_sub_right,he] at hbad
  linarith [mul_pos hrp (sub_pos.mpr hv)]

theorem new_bounded (a : Fin n → E d) (b b' : Fin n → ℝ) (z : E d)
    (hB : Bornology.IsBounded (Hpoly a b)) (h : ∀ i, b' i < 2 * b i - ⟪a i,z⟫) :
    Bornology.IsBounded (Hpoly a b') := by
  let f := fun w : E d => (2:ℝ) • w - z
  have hc : Continuous f := by dsimp [f]; fun_prop
  apply ((hpoly_compact a b hB).image hc).isBounded.subset
  intro w hw
  refine ⟨(1/2:ℝ) • (w+z), ?_, ?_⟩
  · intro i
    rw [real_inner_smul_right,inner_add_right]
    linarith [hw i, h i]
  · dsimp [f]; module

theorem near_feasible (a : Fin n → E d) (b : Fin n → ℝ) :
    ∀ᶠ b' in 𝓝 b, ∀ s : basisSets a, corner a s b' ∈ Hpoly a b' → corner a s b ∈ Hpoly a b := by
  apply eventually_all.mpr
  intro s
  by_cases h : corner a s b ∈ Hpoly a b
  · exact Eventually.of_forall fun _ _ => h
  · change ¬ ∀ i, _ ≤ _ at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hc : Continuous (fun z => ⟪a i,corner a s z⟫) :=
      continuous_const.inner (corner a s).continuous_of_finiteDimensional
    have H := (isOpen_lt (continuous_apply i) hc).mem_nhds (lt_of_not_ge hi)
    filter_upwards [H] with z hz hzP
    exact False.elim (not_lt_of_ge (hzP i) hz)

theorem near_exposed (a : Fin n → E d) (b : Fin n → ℝ) (u : E d) (g : E d →ₗ[ℝ] ℝ)
    (hg : ∀ y ∈ Hpoly a b, y ≠ u → g u < g y) :
    ∀ᶠ b' in 𝓝 b, ∀ s : basisSets a, corner a s b ∈ Hpoly a b →
      corner a s b ≠ u → g u < g (corner a s b') := by
  apply eventually_all.mpr
  intro s
  by_cases hn : corner a s b ∈ Hpoly a b ∧ corner a s b ≠ u
  · have hc := (g.comp (corner a s)).continuous_of_finiteDimensional
    have H := (isOpen_lt (f := fun _ => g u) continuous_const hc).mem_nhds (hg _ hn.1 hn.2)
    filter_upwards [H] with z hz _ _ using hz
  · exact Eventually.of_forall fun _ h1 h2 => (hn ⟨h1,h2⟩).elim

theorem exposed_lift (a : Fin n → E d) (b b' : Fin n → ℝ) (u : E d) (g : E d →ₗ[ℝ] ℝ)
    (hu : u ∈ Hpoly a b') (hB : Bornology.IsBounded (Hpoly a b'))
    (hf : ∀ s : basisSets a, corner a s b' ∈ Hpoly a b' → corner a s b ∈ Hpoly a b)
    (he : ∀ s : basisSets a, corner a s b ∈ Hpoly a b → corner a s b ≠ u → g u < g (corner a s b')) :
    ∃ s : basisSets a, corner a s b' ∈ (Hpoly a b').extremePoints ℝ ∧ corner a s b = u := by
  let P := Hpoly a b'
  let l := (-g).toContinuousLinearMap
  let F := {y ∈ P | ∀ z ∈ P, l z ≤ l y}
  have hF : IsExposed ℝ P F := fun _ => ⟨l,rfl⟩
  have hc : IsCompact P := hpoly_compact a b' hB
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨u,hu⟩ l.continuous.continuousOn
  obtain ⟨w,hw⟩ := (hF.isCompact hc).extremePoints_nonempty ⟨z,hz,hm⟩
  have hwP := hF.isExtreme.extremePoints_subset_extremePoints hw
  obtain ⟨s,hs⟩ := exists_corner a b' hwP
  refine ⟨s,hs ▸ hwP, ?_⟩
  by_contra h
  have hlt := he s (hf s (hs ▸ hwP.1)) h
  have hle := hw.1.2 u hu
  change -g u ≤ -g w at hle
  rw [hs] at hlt
  linarith

/-- When two feasible bases differ in one row, their points either coincide or span an edge.
    The original polyhedron may have more than d active rows at a vertex. -/
theorem old_edge (a : Fin n → E d) (b : Fin n → ℝ) (s t : basisSets a)
    (hs : corner a s b ∈ Hpoly a b) (ht : corner a t b ∈ Hpoly a b)
    (hc : (s.val \ t.val).card = 1) :
    corner a s b = corner a t b ∨ Adj (Hpoly a b) (corner a s b) (corner a t b) := by
  classical
  by_cases eq : corner a s b = corner a t b
  · exact Or.inl eq
  refine Or.inr ⟨eq,?_⟩
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  let J := s.val ∩ t.val
  have unique : ∀ i ∈ s.val, i ≠ j → i ∈ t.val := by
    intro i hi hne
    by_contra h
    have hi' := Finset.mem_sdiff.mpr ⟨hi,h⟩
    rw [hj,Finset.mem_singleton] at hi'
    exact hne hi'
  let x := corner a s b
  let y := corner a t b
  have hxJ : x ∈ faceOf a b J := ⟨hs, fun i hi => corner_tight a s b ⟨i,(Finset.mem_inter.mp hi).1⟩⟩
  have hyJ : y ∈ faceOf a b J := ⟨ht, fun i hi => corner_tight a t b ⟨i,(Finset.mem_inter.mp hi).2⟩⟩
  have hden : ⟪a j,y⟫ - ⟪a j,x⟫ ≠ 0 := by
    intro h
    apply eq
    apply (rows a s).injective
    funext i
    change ⟪a i.val,x⟫ = ⟪a i.val,y⟫
    by_cases e : i.val = j
    · rw [e]; exact (sub_eq_zero.mp h).symm
    · have hi : i.val ∈ J := Finset.mem_inter.mpr ⟨i.property,unique _ i.property e⟩
      exact (hxJ.2 _ hi).trans (hyJ.2 _ hi).symm
  have hseg : faceOf a b J = segment ℝ x y := by
    apply Set.Subset.antisymm
    · intro z hz
      let r := (⟪a j,z⟫-⟪a j,x⟫)/(⟪a j,y⟫-⟪a j,x⟫)
      apply mem_segment_of_mem_line _ (extreme_corner a s b hs) (extreme_corner a t b ht) hz.1 eq (r := r)
      apply (rows a s).injective
      funext i
      rw [rows_apply, rows_apply, inner_add_right,real_inner_smul_right,inner_sub_right]
      by_cases e : i.val = j
      · rw [e]; dsimp [r]; field_simp; ring
      · have hi : i.val ∈ J := Finset.mem_inter.mpr ⟨i.property,unique _ i.property e⟩
        rw [hz.2 _ hi,hxJ.2 _ hi,hyJ.2 _ hi]; ring
    · exact (faceOf_convex a b J).segment_subset hxJ hyJ
  rw [← hseg]
  exact isExtreme_faceOf a b J

theorem unique_basis (a : Fin n → E d) {b' : Fin n → ℝ} (hr : regular a b')
    {s t : basisSets a} (h : corner a s b' = corner a t b') : s = t := by
  apply Subtype.ext
  rw [← tight_regular a hr s,h,tight_regular a hr t]

noncomputable def project (a : Fin n → E d) (b b' : Fin n → ℝ) (x : E d) : E d := by
  classical
  exact if h : ∃ s : basisSets a, corner a s b' = x then corner a h.choose b else 0

theorem project_corner (a : Fin n → E d) (b b' : Fin n → ℝ) (hr : regular a b') (s : basisSets a) :
    project a b b' (corner a s b') = corner a s b := by
  classical
  have h : ∃ t : basisSets a, corner a t b' = corner a s b' := ⟨s,rfl⟩
  rw [project,dif_pos h,unique_basis a hr h.choose_spec]

theorem project_adj (hd : 1 ≤ d) (a : Fin n → E d) (b b' : Fin n → ℝ)
    (hr : regular a b') (hf : ∀ s : basisSets a, corner a s b' ∈ Hpoly a b' → corner a s b ∈ Hpoly a b)
    {x y : E d} (hadj : Adj (Hpoly a b') x y) :
    project a b b' x = project a b b' y ∨ Adj (Hpoly a b) (project a b b' x) (project a b b' y) := by
  classical
  have hx := adj_right_mem_extremePoints (show Adj (Hpoly a b') y x from
    ⟨hadj.1.symm,segment_symm ℝ x y ▸ hadj.2⟩)
  have hy := adj_right_mem_extremePoints hadj
  obtain ⟨s,rfl⟩ := exists_corner a b' hx
  obtain ⟨t,rfl⟩ := exists_corner a b' hy
  rw [project_corner a b b' hr,project_corner a b b' hr]
  apply old_edge a b s t (hf s hx.1) (hf t hy.1)
  have hcard : (TightSet a b' (corner a s b')).ncard = d := by
    rw [← card_tightFinset_eq_ncard,tight_regular a hr,s.property.1]
  have his := adj_inter_tightFinset_card hd a b' hx hy hcard hadj
  rw [tight_regular a hr,tight_regular a hr] at his
  have h := Finset.card_sdiff_add_card_inter s.val t.val
  rw [s.property.1,his] at h
  omega

theorem choose_simple (hd : 1 ≤ d) (a : Fin n → E d) (b : Fin n → ℝ)
    (hF : IsFacetPresentation a b) (hB : Bornology.IsBounded (Hpoly a b))
    {u v : E d} (hu : u ∈ (Hpoly a b).extremePoints ℝ) (hv : v ∈ (Hpoly a b).extremePoints ℝ) :
    ∃ b' : Fin n → ℝ, IsFacetPresentation a b' ∧ Bornology.IsBounded (Hpoly a b') ∧ IsSimple a b' ∧
      ∃ x ∈ (Hpoly a b').extremePoints ℝ, ∃ y ∈ (Hpoly a b').extremePoints ℝ,
        ∀ L, Reach (Hpoly a b') L x y → Reach (Hpoly a b) L u v := by
  classical
  obtain ⟨z,hz⟩ := strict_center a b hF
  choose q hq hvio using hF.2
  obtain ⟨g,hg⟩ := exists_strict_functional a b hu
  obtain ⟨f,hh⟩ := exists_strict_functional a b hv
  have safe : ∀ᶠ b' in 𝓝 b, ∀ i, b' i < 2 * b i - ⟪a i,z⟫ ∧ b' i < ⟪a i,q i⟫ := by
    apply eventually_all.mpr
    intro i
    have h1 : b i < 2*b i-⟪a i,z⟫ := by linarith [hz i]
    have H1 : ∀ᶠ z' in 𝓝 b, z' i < 2*b i-⟪a i,z⟫ :=
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds h1
    have H2 : ∀ᶠ z' in 𝓝 b, z' i < ⟪a i,q i⟫ :=
      (isOpen_lt (continuous_apply i) continuous_const).mem_nhds (hvio i)
    exact H1.and H2
  obtain ⟨b',⟨hsafe,hf,hu',hv'⟩,hpos,hr⟩ := choose_rhs a b _
    (safe.and ((near_feasible a b).and ((near_exposed a b u g hg).and (near_exposed a b v f hh))))
  have hsub : Hpoly a b ⊆ Hpoly a b' := fun w hw i => (hw i).trans (hpos i).le
  have hF' : IsFacetPresentation a b' :=
    ⟨hF.1.mono (interior_mono hsub),fun i => ⟨q i,fun j hj => (hq i j hj).trans (hpos j).le,(hsafe i).2⟩⟩
  have hB' := new_bounded a b b' z hB (fun i => (hsafe i).1)
  obtain ⟨s,hs,hsu⟩ := exposed_lift a b b' u g (hsub hu.1) hB' hf hu'
  obtain ⟨t,ht,htv⟩ := exposed_lift a b b' v f (hsub hv.1) hB' hf hv'
  refine ⟨b',hF',hB',regular_simple a hr ⟨_,hs⟩,_,hs,_,ht,?_⟩
  rintro L ⟨w,h0,hL,hw⟩
  refine ⟨fun k => project a b b' (w k),?_,?_,?_⟩
  · change project a b b' (w 0) = u
    rw [h0, project_corner a b b' hr,hsu]
  · change project a b b' (w L) = v
    rw [hL, project_corner a b b' hr,htv]
  · intro k hk
    rcases hw k hk with he | ha
    · exact Or.inl (congrArg (project a b b') he)
    · exact project_adj hd a b b' hr hf ha

end FiveDeform

open KleeWalkup67.FiveStep

theorem solution {d n : ℕ} (hd : 1 ≤ d)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hF : IsFacetPresentation a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    (u v : EuclideanSpace ℝ (Fin d)) (hu : u ∈ (Hirsch.Hpoly a b).extremePoints ℝ)
    (hv : v ∈ (Hirsch.Hpoly a b).extremePoints ℝ) :
    ∃ b' : Fin n → ℝ, IsFacetPresentation a b' ∧ Bornology.IsBounded (Hirsch.Hpoly a b') ∧ IsSimple a b' ∧
      ∃ x ∈ (Hirsch.Hpoly a b').extremePoints ℝ, ∃ y ∈ (Hirsch.Hpoly a b').extremePoints ℝ,
        ∀ L : ℕ, Hirsch.Reach (Hirsch.Hpoly a b') L x y → Hirsch.Reach (Hirsch.Hpoly a b) L u v := FiveDeform.choose_simple hd a b hF hB hu hv
