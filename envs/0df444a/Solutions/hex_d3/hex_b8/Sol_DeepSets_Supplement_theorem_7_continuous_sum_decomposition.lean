-- Prove2me | solution 1 for DeepSets.Supplement.theorem_7_continuous_sum_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:23:28.724653+00:00
-- url     : https://prove2.me/submissions/61d96aea-6005-400b-bc96-fad8b03a9533

import Definitions.hex_50.hex_16.Def_DeepSets_Supplement_IsPermInvariantOn
import Definitions.hex_29.hex_2e.Def_DeepSets_Supplement_sortedUnitCube
import Definitions.hex_23.hex_5e.Def_DeepSets_Supplement_powerSumMap

open DeepSets.Supplement

private theorem powerSumMap_inj (M : ℕ) : Set.InjOn (powerSumMap M) (sortedUnitCube M) := by
  classical
  intro x hx y hy hxy
  have hpsum (k : ℕ) (hk : k ≤ M) :
      MvPolynomial.aeval x (MvPolynomial.psum (Fin M) ℝ k) =
        MvPolynomial.aeval y (MvPolynomial.psum (Fin M) ℝ k) := by
    have heq := congrFun hxy ⟨k, Nat.lt_succ_of_le hk⟩
    simpa [powerSumMap, MvPolynomial.psum] using heq
  have he : ∀ k : ℕ, k ≤ M →
      MvPolynomial.aeval x (MvPolynomial.esymm (Fin M) ℝ k) =
        MvPolynomial.aeval y (MvPolynomial.esymm (Fin M) ℝ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst k
        simp
      have hnx := congrArg (MvPolynomial.aeval x : MvPolynomial (Fin M) ℝ → ℝ)
        (MvPolynomial.mul_esymm_eq_sum (Fin M) ℝ k)
      have hny := congrArg (MvPolynomial.aeval y : MvPolynomial (Fin M) ℝ → ℝ)
        (MvPolynomial.mul_esymm_eq_sum (Fin M) ℝ k)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at hnx hny
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk0 : (k : ℝ) ≠ 0)
      rw [hnx, hny]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨haeq, halt⟩ := Finset.mem_filter.mp ha
      have hab := Finset.HasAntidiagonal.mem_antidiagonal.mp haeq
      rw [ih a.1 halt (by omega), hpsum a.2 (by omega)]
  let sx : Multiset ℝ := (Finset.univ : Finset (Fin M)).val.map x
  let sy : Multiset ℝ := (Finset.univ : Finset (Fin M)).val.map y
  have hes (k : ℕ) (hk : k ≤ M) : sx.esymm k = sy.esymm k := by
    simpa only [MvPolynomial.aeval_esymm_eq_multiset_esymm] using he k hk
  have hcx : sx.card = M := by simp [sx]
  have hcy : sy.card = M := by simp [sy]
  have hpoly : (sx.map fun t => Polynomial.X - Polynomial.C t).prod =
      (sy.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hcx, hcy]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hes j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hmult : sx = sy := by
    simpa only [Polynomial.roots_multiset_prod_X_sub_C] using
      congrArg Polynomial.roots hpoly
  have hperm : List.Perm (List.ofFn x) (List.ofFn y) := by
    apply Multiset.coe_eq_coe.mp
    simpa only [sx, sy, Fin.univ_val_map] using hmult
  have hlist : List.ofFn x = List.ofFn y :=
    List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr hx.2)
      (List.sortedLE_ofFn_iff.mpr hy.2) hperm
  exact List.ofFn_injective hlist


private theorem powerSum_continuous_inverse (M : ℕ) :
    ∃ g : ↥(powerSumMap M '' sortedUnitCube M) → ↥(sortedUnitCube M),
      Continuous g ∧
      (∀ x : ↥(sortedUnitCube M),
        g ⟨powerSumMap M x.1, Set.mem_image_of_mem (powerSumMap M) x.2⟩ = x) ∧
      (∀ z : ↥(powerSumMap M '' sortedUnitCube M), powerSumMap M (g z).1 = z.1) := by
  classical
  have hcompact : IsCompact (sortedUnitCube M) := by
    have heq : sortedUnitCube M =
        (Set.univ.pi fun _ : Fin M => Set.Icc (0 : ℝ) 1) ∩
          {x : Fin M → ℝ | Monotone x} := by
      ext x
      constructor
      · rintro ⟨hx, hm⟩
        exact ⟨fun i _ => hx i, hm⟩
      · rintro ⟨hx, hm⟩
        exact ⟨fun i => hx i (Set.mem_univ _), hm⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right isClosed_monotone
  letI : CompactSpace ↥(sortedUnitCube M) := isCompact_iff_compactSpace.mp hcompact
  have hcont : Continuous (powerSumMap M) := by
    apply continuous_pi
    intro q
    exact continuous_finsetSum Finset.univ fun m _ => (continuous_apply m).pow (q : ℕ)
  let F : ↥(sortedUnitCube M) → ↥(powerSumMap M '' sortedUnitCube M) :=
    fun x => ⟨powerSumMap M x.1, Set.mem_image_of_mem (powerSumMap M) x.2⟩
  have hF : Continuous F :=
    (hcont.comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective F := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact powerSumMap_inj M x.property y.property (congrArg Subtype.val h)
    · intro z
      obtain ⟨x, hx, hxz⟩ := z.property
      refine ⟨⟨x, hx⟩, ?_⟩
      exact Subtype.ext hxz
  let e : ↥(sortedUnitCube M) ≃ ↥(powerSumMap M '' sortedUnitCube M) :=
    Equiv.ofBijective F hbij
  let h : ↥(sortedUnitCube M) ≃ₜ ↥(powerSumMap M '' sortedUnitCube M) :=
    e.toHomeomorphOfContinuousClosed hF hF.isClosedMap
  refine ⟨h.symm, h.symm.continuous, ?_, ?_⟩
  · intro x
    exact h.symm_apply_apply x
  · intro z
    exact congrArg Subtype.val (h.apply_symm_apply z)



private theorem factor_through_powerSum (M : ℕ) (f : (Fin M → ℝ) → ℝ)
    (hf_inv : IsPermInvariantOn (Set.Icc (0 : ℝ) 1) f)
    (hf_cont : ContinuousOn f (Set.univ.pi fun _ : Fin M => Set.Icc (0 : ℝ) 1)) :
    ∃ ρ : (Fin (M + 1) → ℝ) → ℝ, Continuous ρ ∧
      ∀ x ∈ Set.univ.pi (fun _ : Fin M => Set.Icc (0 : ℝ) 1),
        f x = ρ (powerSumMap M x) := by
  classical
  obtain ⟨g, hg, hleft, _⟩ := powerSum_continuous_inverse M
  have hcompact : IsCompact (sortedUnitCube M) := by
    have heq : sortedUnitCube M =
        (Set.univ.pi fun _ : Fin M => Set.Icc (0 : ℝ) 1) ∩
          {x : Fin M → ℝ | Monotone x} := by
      ext x
      constructor
      · rintro ⟨hx, hm⟩
        exact ⟨fun i _ => hx i, hm⟩
      · rintro ⟨hx, hm⟩
        exact ⟨fun i => hx i (Set.mem_univ _), hm⟩
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right isClosed_monotone
  have hE : Continuous (powerSumMap M) := by
    apply continuous_pi
    intro q
    exact continuous_finsetSum Finset.univ fun m _ => (continuous_apply m).pow (q : ℕ)
  have hZ : IsClosed (powerSumMap M '' sortedUnitCube M) :=
    (hcompact.image hE).isClosed
  have hsub : sortedUnitCube M ⊆ Set.univ.pi (fun _ : Fin M => Set.Icc (0 : ℝ) 1) :=
    fun x hx i _ => hx.1 i
  have hfS : Continuous (fun x : ↥(sortedUnitCube M) => f x.1) :=
    (hf_cont.mono hsub).domRestrict
  let F : C(↥(powerSumMap M '' sortedUnitCube M), ℝ) :=
    ⟨fun z => f (g z).1, hfS.comp hg⟩
  obtain ⟨ρ, hρ⟩ := F.exists_restrict_eq hZ
  refine ⟨ρ, ρ.continuous, ?_⟩
  intro x hx
  let y : Fin M → ℝ := x ∘ Tuple.sort x
  have hy : y ∈ sortedUnitCube M :=
    ⟨fun i => hx _ (Set.mem_univ _), Tuple.monotone_sort x⟩
  have hEyx : powerSumMap M y = powerSumMap M x := by
    ext q
    exact Equiv.sum_comp (Tuple.sort x) (fun m => x m ^ (q : ℕ))
  let z : ↥(powerSumMap M '' sortedUnitCube M) :=
    ⟨powerSumMap M y, Set.mem_image_of_mem (powerSumMap M) hy⟩
  have hgz : g z = ⟨y, hy⟩ := hleft ⟨y, hy⟩
  have hρy : ρ (powerSumMap M y) = f y := by
    have h := congrArg (fun H : C(↥(powerSumMap M '' sortedUnitCube M), ℝ) => H z) hρ
    change ρ (powerSumMap M y) = f (g z).1 at h
    simpa only [hgz] using h
  calc
    f x = f y := (hf_inv x (fun i => hx i (Set.mem_univ _)) (Tuple.sort x)).symm
    _ = ρ (powerSumMap M y) := hρy.symm
    _ = ρ (powerSumMap M x) := congrArg ρ hEyx

theorem solution (M : ℕ) :
    (∀ f : (Fin M → ℝ) → ℝ,
      (IsPermInvariantOn (Set.Icc (0 : ℝ) 1) f ∧
        ContinuousOn f (Set.univ.pi fun _ : Fin M => Set.Icc (0 : ℝ) 1)) ↔
      ∃ (φ : ℝ → Fin (M + 1) → ℝ) (ρ : (Fin (M + 1) → ℝ) → ℝ),
        Continuous φ ∧ Continuous ρ ∧
          ∀ x ∈ Set.univ.pi (fun _ : Fin M => Set.Icc (0 : ℝ) 1), f x = ρ (∑ m, φ (x m))) ∧
    (∃ φ : ℝ → Fin (M + 1) → ℝ, Continuous φ ∧
      ∀ f : (Fin M → ℝ) → ℝ,
        IsPermInvariantOn (Set.Icc (0 : ℝ) 1) f →
        ContinuousOn f (Set.univ.pi fun _ : Fin M => Set.Icc (0 : ℝ) 1) →
        ∃ ρ : (Fin (M + 1) → ℝ) → ℝ, Continuous ρ ∧
          ∀ x ∈ Set.univ.pi (fun _ : Fin M => Set.Icc (0 : ℝ) 1), f x = ρ (∑ m, φ (x m))) := by
  classical
  let φ : ℝ → Fin (M + 1) → ℝ := fun t q => t ^ (q : ℕ)
  have hφ : Continuous φ := by
    apply continuous_pi
    intro q
    exact continuous_id.pow (q : ℕ)
  have hsum (x : Fin M → ℝ) : ∑ m, φ (x m) = powerSumMap M x := by
    ext q
    simp [φ, powerSumMap, Finset.sum_apply]
  have hfactor (f : (Fin M → ℝ) → ℝ)
      (hi : IsPermInvariantOn (Set.Icc (0 : ℝ) 1) f)
      (hc : ContinuousOn f (Set.univ.pi fun _ : Fin M => Set.Icc (0 : ℝ) 1)) :
      ∃ ρ : (Fin (M + 1) → ℝ) → ℝ, Continuous ρ ∧
        ∀ x ∈ Set.univ.pi (fun _ : Fin M => Set.Icc (0 : ℝ) 1), f x = ρ (∑ m, φ (x m)) := by
    obtain ⟨ρ, hρ, heq⟩ := factor_through_powerSum M f hi hc
    exact ⟨ρ, hρ, fun x hx => (heq x hx).trans (congrArg ρ (hsum x).symm)⟩
  refine ⟨?_, ⟨φ, hφ, hfactor⟩⟩
  intro f
  constructor
  · rintro ⟨hi, hc⟩
    obtain ⟨ρ, hρ, heq⟩ := hfactor f hi hc
    exact ⟨φ, ρ, hφ, hρ, heq⟩
  · rintro ⟨ψ, ρ, hψ, hρ, heq⟩
    constructor
    · intro x hx π
      have hcube : x ∈ Set.univ.pi (fun _ : Fin M => Set.Icc (0 : ℝ) 1) :=
        fun i _ => hx i
      have hperm : (x ∘ π) ∈ Set.univ.pi (fun _ : Fin M => Set.Icc (0 : ℝ) 1) :=
        fun i _ => hx (π i)
      rw [heq (x ∘ π) hperm, heq x hcube]
      congr 1
      exact Equiv.sum_comp π (fun m => ψ (x m))
    · have hc : Continuous (fun x : Fin M → ℝ => ρ (∑ m, ψ (x m))) :=
        hρ.comp (continuous_finsetSum Finset.univ fun m _ => hψ.comp (continuous_apply m))
      exact hc.continuousOn.congr (fun x hx => heq x hx)


