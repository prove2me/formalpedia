-- Prove2me | solution 1 for KDistinctLB.theorem_6_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:49:46.560709+00:00
-- url     : https://prove2.me/submissions/4fa177a8-6d9d-40d3-9c19-14ccb6afbb10

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_23.hex_e3.Thm_KDistinctLB_proposition_4_4
import Theorems.hex_36.hex_20.Thm_KDistinctLB_lemma_3_18
import Theorems.hex_d3.hex_1a.Thm_KDistinctLB_theorem_5_2
import Theorems.hex_ff.hex_df.Thm_KDistinctLB_theorem_6_9

open Classical

universe u v w

open KDistinctLB

namespace KD610

variable {n q : ℕ} [NeZero q]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]


def IsPair (μ : Setoid (Fin n)) (P : Finset (Fin n)) : Prop :=
  P.card = 2 ∧ ∀ x y, μ x y ↔ (x = y ∨ (x ∈ P ∧ y ∈ P))

def pairSetoid (P : Finset (Fin n)) : Setoid (Fin n) where
  r x y := x = y ∨ (x ∈ P ∧ y ∈ P)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩),
    fun h1 h2 => by
      rcases h1 with h1 | h1
      · subst h1; exact h2
      · rcases h2 with h2 | h2
        · subst h2; exact Or.inr h1
        · exact Or.inr ⟨h1.1, h2.2⟩⟩

lemma isPair_pairSetoid (P : Finset (Fin n)) (hP : P.card = 2) : IsPair (pairSetoid P) P :=
  ⟨hP, fun _ _ => Iff.rfl⟩

lemma isPair_eq {μ ν : Setoid (Fin n)} {P : Finset (Fin n)} (h1 : IsPair μ P) (h2 : IsPair ν P) :
    μ = ν := by
  ext x y
  exact (h1.2 x y).trans (h2.2 x y).symm

lemma blk_eq_iff {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (x y : Fin n) :
    blk μ x = blk μ y ↔ (x = y ∨ (x ∈ P ∧ y ∈ P)) := by
  rw [← hμ.2 x y]
  exact Quotient.eq

lemma blockSet_mem {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (x : Fin n)
    (hx : x ∈ P) : blockSet μ (blk μ x) = P := by
  ext y
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, blk_eq_iff hμ]
  constructor
  · rintro (h | h)
    · rw [h]; exact hx
    · exact h.1
  · intro hy
    exact Or.inr ⟨hy, hx⟩

lemma blockSet_nmem {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (x : Fin n)
    (hx : x ∉ P) : blockSet μ (blk μ x) = {x} := by
  ext y
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, blk_eq_iff hμ,
    Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h.2 hx
  · intro h
    exact Or.inl h

lemma kEqL_iff {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) (S : Finset (Fin n)) :
    S ∈ kEqL 2 μ ↔ P ⊆ S := by
  obtain ⟨a, b, hab, hP⟩ := Finset.card_eq_two.mp hμ.1
  have haP : a ∈ P := by rw [hP]; simp
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep B
    have hsub : S.filter (fun i => blk μ i = blk μ x) ⊆ blockSet μ (blk μ x) := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi.2
    by_cases hx : x ∈ P
    · rw [blockSet_mem hμ x hx] at hsub
      have hcard : P.card ≤ (S.filter (fun i => blk μ i = blk μ x)).card := by
        rw [hμ.1]; exact hB
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      intro i hi
      rw [← heq] at hi
      exact (Finset.mem_filter.mp hi).1
    · rw [blockSet_nmem hμ x hx] at hsub
      have h1 := Finset.card_le_card hsub
      have hB' : 2 ≤ (S.filter (fun i => blk μ i = blk μ x)).card := hB
      rw [Finset.card_singleton] at h1
      omega
  · intro hPS
    refine ⟨blk μ a, ?_⟩
    have hsub : P ⊆ S.filter (fun i => blk μ i = blk μ a) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨hPS hi, (blk_eq_iff hμ i a).mpr (Or.inr ⟨hi, haP⟩)⟩
    have := Finset.card_le_card hsub
    rw [hμ.1] at this
    exact this

lemma isPair_base (μ₀ : Setoid (Fin n))
    (h₀ : ∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) :
    ∃ P, IsPair μ₀ P := by
  obtain ⟨b, hb2, hb1⟩ := h₀
  refine ⟨blockSet μ₀ b, hb2, fun x y => ?_⟩
  have hrel : μ₀ x y ↔ blk μ₀ x = blk μ₀ y := Quotient.eq.symm
  rw [hrel]
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hxy
    by_cases hxb : blk μ₀ x = b
    · exact Or.inr ⟨hxb, hxy ▸ hxb⟩
    · have h1 := hb1 _ hxb
      unfold blockSize at h1
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
      have hx : x ∈ blockSet μ₀ (blk μ₀ x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hy : y ∈ blockSet μ₀ (blk μ₀ x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
      rw [hz, Finset.mem_singleton] at hx hy
      exact Or.inl (hx.trans hy.symm)
  · rintro (h | h)
    · rw [h]
    · rw [h.1, h.2]

lemma isPair_perm (π : Equiv.Perm (Fin n)) {μ : Setoid (Fin n)} {P : Finset (Fin n)}
    (hμ : IsPair μ P) : IsPair (permPart π μ) (P.map π.toEmbedding) := by
  refine ⟨by rw [Finset.card_map, hμ.1], fun x y => ?_⟩
  unfold permPart
  rw [Setoid.comap_rel, hμ.2]
  simp only [Finset.mem_map_equiv]
  constructor
  · rintro (h | h)
    · exact Or.inl (π.symm.injective h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr h

lemma orbit_isPair (μ₀ : Setoid (Fin n))
    (h₀ : ∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) (μ : Setoid (Fin n))
    (hμ : μ ∈ orbit μ₀) : ∃ P, IsPair μ P := by
  obtain ⟨P₀, hP₀⟩ := isPair_base μ₀ h₀
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hμ
  obtain ⟨π, rfl⟩ := hμ
  exact ⟨_, isPair_perm π hP₀⟩

lemma Mrho_contr {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (ρ : R) (v : EuclideanSpace ℂ I) :
    ‖app (P.Mrho ρ) v‖ ≤ ‖v‖ := by
  have h : ∀ j, ‖app (P.Mrho ρ) v j‖ ≤ ‖v j‖ := by
    intro j
    rw [app_apply]
    simp only [HiddenProblem.Mrho, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      split_ifs <;> simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · simp
  have h2 : ‖app (P.Mrho ρ) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2

lemma kEqKS_isKS (μ₀ : Setoid (Fin n)) : IsKnowledgeSystem (kEqKS 2 (orbit μ₀)) := by
  intro μ
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    simp at hB
  · rintro S S' hSS' ⟨B, hB⟩
    exact ⟨B, hB.trans (Finset.card_le_card (Finset.filter_subset_filter _ hSS'))⟩


lemma isPair_block (μ₀ : Setoid (Fin n))
    (h₀ : ∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) :
    ∃ b, IsPair μ₀ (blockSet μ₀ b) ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1 := by
  obtain ⟨b, hb2, hb1⟩ := h₀
  refine ⟨b, ⟨hb2, fun x y => ?_⟩, hb1⟩
  have hrel : μ₀ x y ↔ blk μ₀ x = blk μ₀ y := Quotient.eq.symm
  rw [hrel]
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hxy
    by_cases hxb : blk μ₀ x = b
    · exact Or.inr ⟨hxb, hxy ▸ hxb⟩
    · have h1 := hb1 _ hxb
      unfold blockSize at h1
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
      have hx : x ∈ blockSet μ₀ (blk μ₀ x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hy : y ∈ blockSet μ₀ (blk μ₀ x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
      rw [hz, Finset.mem_singleton] at hx hy
      exact Or.inl (hx.trans hy.symm)
  · rintro (h | h)
    · rw [h]
    · rw [h.1, h.2]

/-- The pair of a pair partition. -/
noncomputable def pairOf (μ : Setoid (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∃ y, y ≠ x ∧ μ x y

lemma pairOf_eq {μ : Setoid (Fin n)} {P : Finset (Fin n)} (hμ : IsPair μ P) : pairOf μ = P := by
  ext x
  simp only [pairOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hyx, hxy⟩
    rcases (hμ.2 x y).mp hxy with h | h
    · exact absurd h.symm hyx
    · exact h.1
  · intro hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by rw [hμ.1]; norm_num : 1 < P.card) x
    exact ⟨y, hyx, (hμ.2 x y).mpr (Or.inr ⟨hx, hy⟩)⟩

/-! ### Transport between the plain and the highlighted Element Distinctness problems -/

section Transport

variable (μ₀ : Setoid (Fin n)) (P₀ : Finset (Fin n)) (hP₀ : IsPair μ₀ P₀)
include hP₀

lemma mem_horbit_of (μ : orbit μ₀) : (μ.1, pairOf μ.1) ∈ horbit (μ₀, P₀) := by
  obtain ⟨π, hπ⟩ := Finset.mem_image.mp μ.2
  have hpair : IsPair μ.1 (P₀.map π.toEmbedding) := hπ.2 ▸ isPair_perm π hP₀
  rw [pairOf_eq hpair]
  simp only [horbit, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨π, ?_⟩
  simp only [permHPart]
  rw [hπ.2]

omit hP₀ in
lemma mem_orbit_of (μ' : horbit (μ₀, P₀)) : μ'.1.1 ∈ orbit μ₀ := by
  obtain ⟨π, hπ⟩ := Finset.mem_image.mp μ'.2
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨π, by rw [← hπ.2]; rfl⟩

lemma pairOf_horbit (μ' : horbit (μ₀, P₀)) : pairOf μ'.1.1 = μ'.1.2 := by
  obtain ⟨π, hπ⟩ := Finset.mem_image.mp μ'.2
  rw [← hπ.2]
  exact pairOf_eq (isPair_perm π hP₀)

noncomputable def eMap (μ : orbit μ₀) : horbit (μ₀, P₀) := ⟨(μ.1, pairOf μ.1), mem_horbit_of μ₀ P₀ hP₀ μ⟩

noncomputable def EMap (j : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) :
    RelaxedIdx (fun μ : horbit (μ₀, P₀) => μ.1.1) q := ⟨eMap μ₀ P₀ hP₀ j.1, j.2⟩

lemma eMap_bij : Function.Bijective (eMap μ₀ P₀ hP₀) := by
  constructor
  · intro μ₁ μ₂ h
    apply Subtype.ext
    exact congrArg (fun x => x.1.1) h
  · intro μ'
    refine ⟨⟨μ'.1.1, mem_orbit_of μ₀ P₀ μ'⟩, ?_⟩
    apply Subtype.ext
    show (μ'.1.1, pairOf μ'.1.1) = μ'.1
    rw [pairOf_horbit μ₀ P₀ hP₀ μ']

lemma EMap_bij : Function.Bijective (EMap (q := q) μ₀ P₀ hP₀) := by
  constructor
  · rintro ⟨μ₁, z₁⟩ ⟨μ₂, z₂⟩ h
    have h1 : eMap μ₀ P₀ hP₀ μ₁ = eMap μ₀ P₀ hP₀ μ₂ := congrArg Sigma.fst h
    have hμ : μ₁ = μ₂ := (eMap_bij μ₀ P₀ hP₀).1 h1
    subst hμ
    have h2 := (Sigma.mk.inj_iff.mp h).2
    have h3 : z₁ = z₂ := eq_of_heq h2
    rw [h3]
  · rintro ⟨μ', z'⟩
    refine ⟨⟨⟨μ'.1.1, mem_orbit_of μ₀ P₀ μ'⟩, z'⟩, ?_⟩
    have h1 : eMap μ₀ P₀ hP₀ ⟨μ'.1.1, mem_orbit_of μ₀ P₀ μ'⟩ = μ' := by
      apply Subtype.ext
      show (μ'.1.1, pairOf μ'.1.1) = μ'.1
      rw [pairOf_horbit μ₀ P₀ hP₀ μ']
    exact Sigma.ext h1 HEq.rfl

lemma card_orbit_eq : (orbit μ₀).card = (horbit (μ₀, P₀)).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_of_bijective (eMap_bij μ₀ P₀ hP₀)

end Transport


/-! ### Knowledge operators of uniform problems, entrywise -/

lemma knowOp_apply {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (hpos : ∀ μ, 0 < P.typeProb μ)
    (L : M → Set (Finset (Fin n))) (j : I) (x : Inp n q) :
    P.knowOp L j x = ((Real.sqrt ((q : ℝ) ^ n * P.prob j) : ℝ) : ℂ) *
      fourierProj (L (P.typ j)) (P.str j) x := by
  have hT : ∀ μ, (P.knowOpT L μ) j x = ∑ y, P.UpsT μ j y * fourierProj (L μ) y x :=
    fun μ => rfl
  simp only [HiddenProblem.knowOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hT]
  rw [Finset.sum_eq_single (P.typ j)]
  · rw [Finset.sum_eq_single (P.str j)]
    · simp only [HiddenProblem.UpsT, and_self, if_true]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (hpos _).le,
        mul_div_cancel₀ _ (hpos _).ne']
    · intro y _ hy
      simp only [HiddenProblem.UpsT, true_and, if_neg (Ne.symm hy), zero_mul]
    · simp
  · intro μ _ hμ
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun y _ => ?_))
    simp only [HiddenProblem.UpsT, if_neg (fun h : P.typ j = μ ∧ _ => hμ h.1.symm), zero_mul]
  · simp

lemma typeProb_relaxedUniform {Ty R : Type*} (Mc : Finset Ty) (part : Ty → Setoid (Fin n))
    (correct : Ty → R → Prop) (μ : Mc) :
    (relaxedUniform (q := q) Mc part correct).typeProb μ = 1 / (Mc.card : ℝ) := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [HiddenProblem.typeProb, relaxedUniform, relaxedProblem]
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, ZMod.card]
    have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks (part μ.1) := pow_pos hq _
    unfold numBlocks at hqn ⊢
    push_cast
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

lemma relaxedUniform_dist {Ty R : Type*} (Mc : Finset Ty) (part : Ty → Setoid (Fin n))
    (correct : Ty → R → Prop) (hMc : Mc.Nonempty) :
    (relaxedUniform (q := q) Mc part correct).IsDistribution ∧
      ∀ μ, 0 < (relaxedUniform (q := q) Mc part correct).typeProb μ := by
  have hc : (0 : ℝ) < Mc.card := by exact_mod_cast hMc.card_pos
  refine ⟨⟨fun j => ?_, ?_⟩, fun μ => by
    rw [typeProb_relaxedUniform]
    exact one_div_pos.mpr hc⟩
  · simp only [relaxedUniform, relaxedProblem]
    positivity
  · have hsum : ∑ j, (relaxedUniform (q := q) Mc part correct).prob j =
        ∑ μ, (relaxedUniform (q := q) Mc part correct).typeProb μ := by
      simp only [HiddenProblem.typeProb]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_eq_single ((relaxedUniform (q := q) Mc part correct).typ j)]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg (Ne.symm hb)]
      · simp
    rw [hsum]
    simp only [typeProb_relaxedUniform, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
    field_simp

lemma typeProb_hlUniform (Mc : Finset (HPart n)) (μ : Mc) :
    (hlUniform (q := q) Mc).typeProb μ = 1 / (Mc.card : ℝ) := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [HiddenProblem.typeProb, hlUniform, hlProblem, relaxedProblem]
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, ZMod.card]
    have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks μ.1.1 := pow_pos hq _
    unfold numBlocks at hqn ⊢
    push_cast
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

lemma orbit_isPair' {μ₀ : Setoid (Fin n)} {P₀ : Finset (Fin n)} (hP₀ : IsPair μ₀ P₀)
    (μ : Setoid (Fin n)) (hμ : μ ∈ orbit μ₀) : ∃ P, IsPair μ P := by
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hμ
  obtain ⟨π, rfl⟩ := hμ
  exact ⟨_, isPair_perm π hP₀⟩

/-- The knowledge of the plain problem equals that of the highlighted one. -/
lemma knowledge_transport (μ₀ : Setoid (Fin n)) (P₀ : Finset (Fin n)) (hP₀ : IsPair μ₀ P₀)
    {W : Type*} [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) :
    ‖app (liftA ((kEqOrbit (q := q) 2 μ₀).knowOp (kEqKS 2 (orbit μ₀)))) ψ‖ =
      ‖app (liftA ((hlUniform (q := q) (horbit (μ₀, P₀))).knowOp (hlKS (horbit (μ₀, P₀))))) ψ‖ := by
  have hne1 : (orbit μ₀).Nonempty := ⟨μ₀, mem_orbit_of μ₀ P₀ ⟨(μ₀, P₀), by
    simp only [horbit, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨1, by
      unfold permHPart permPart
      refine Prod.ext ?_ ?_
      · ext x y
        simp only [Setoid.comap_rel]
        rfl
      · ext y
        simp only [Finset.mem_map_equiv]
        rfl⟩⟩⟩
  have hne2 : (horbit (μ₀, P₀)).Nonempty := by
    rw [← Finset.card_pos, ← card_orbit_eq μ₀ P₀ hP₀]
    exact hne1.card_pos
  have hpos1 : ∀ μ, 0 < (kEqOrbit (q := q) 2 μ₀).typeProb μ :=
    (relaxedUniform_dist (q := q) (orbit μ₀) id (kEqCorrect 2) hne1).2
  have hpos2 : ∀ μ, 0 < (hlUniform (q := q) (horbit (μ₀, P₀))).typeProb μ := by
    intro μ
    rw [typeProb_hlUniform]
    exact one_div_pos.mpr (by exact_mod_cast hne2.card_pos)
  have hK : ∀ (j : RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q) (x : Inp n q),
      (hlUniform (q := q) (horbit (μ₀, P₀))).knowOp (hlKS (horbit (μ₀, P₀)))
        (EMap μ₀ P₀ hP₀ j) x =
      (kEqOrbit (q := q) 2 μ₀).knowOp (kEqKS 2 (orbit μ₀)) j x := by
    intro j x
    rw [knowOp_apply _ hpos2, knowOp_apply _ hpos1]
    have hprob : (hlUniform (q := q) (horbit (μ₀, P₀))).prob (EMap μ₀ P₀ hP₀ j) =
        (kEqOrbit (q := q) 2 μ₀).prob j := by
      show 1 / ((horbit (μ₀, P₀)).card : ℝ) / (q : ℝ) ^ numBlocks j.1.1 =
        1 / ((orbit μ₀).card : ℝ) / (q : ℝ) ^ numBlocks j.1.1
      rw [card_orbit_eq μ₀ P₀ hP₀]
    have hL : hlKS (horbit (μ₀, P₀)) ((hlUniform (q := q) (horbit (μ₀, P₀))).typ
        (EMap μ₀ P₀ hP₀ j)) = kEqKS 2 (orbit μ₀) ((kEqOrbit (q := q) 2 μ₀).typ j) := by
      show {S | pairOf j.1.1 ⊆ S} = kEqL 2 j.1.1
      obtain ⟨P, hP⟩ := orbit_isPair' hP₀ j.1.1 j.1.2
      ext S
      rw [Set.mem_setOf_eq, kEqL_iff hP, pairOf_eq hP]
    rw [hprob, hL]
    rfl
  have hco : ∀ {I : Type} [Fintype I] (K : Matrix I (Inp n q) ℂ) (j : I) (w : Reg n q W),
      app (liftA K) ψ (j, w) = ∑ x, K j x * ψ (x, w) := by
    intro I _ K j w
    rw [app_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single w]
    · simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro a' _ ha'
      simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha']
    · simp
  have h2 : ‖app (liftA ((kEqOrbit (q := q) 2 μ₀).knowOp (kEqKS 2 (orbit μ₀)))) ψ‖ ^ 2 =
      ‖app (liftA ((hlUniform (q := q) (horbit (μ₀, P₀))).knowOp
        (hlKS (horbit (μ₀, P₀))))) ψ‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    refine Fintype.sum_bijective (fun p => (EMap μ₀ P₀ hP₀ p.1, p.2))
      ((EMap_bij μ₀ P₀ hP₀).prodMap Function.bijective_id) _ _ ?_
    rintro ⟨j, w⟩
    simp only [hco, hK]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

end KD610

namespace KD610

lemma arith1 (c d a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 2 ≤ 4 * b) :
    2 + 2 * d ^ 2 * b ≤ (2 * c ^ 2 + 2 * d ^ 2 + 4) * (a + b) := by
  nlinarith [sq_nonneg c, sq_nonneg d, mul_nonneg (sq_nonneg c) ha, mul_nonneg (sq_nonneg c) hb,
    mul_nonneg (sq_nonneg d) ha]

lemma arith2 (c d a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * c ^ 2 * a + 2 * d ^ 2 * b ≤ (2 * c ^ 2 + 2 * d ^ 2 + 4) * (a + b) := by
  nlinarith [sq_nonneg c, sq_nonneg d, mul_nonneg (sq_nonneg c) ha, mul_nonneg (sq_nonneg c) hb,
    mul_nonneg (sq_nonneg d) ha]

lemma arith3 (y z : ℝ) : (y + z) ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 := by
  nlinarith [sq_nonneg (y - z)]

end KD610

open KD610 in
/-- **Theorem 6.10** (arXiv:2604.05133v2, p. 39). -/
theorem solution :
    ∀ cq : ℝ, 0 < cq → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], cq * (n : ℝ) ^ 2 ≤ q →
      ∀ μ₀ : Setoid (Fin n), (∃ b, blockSize μ₀ b = 2 ∧ ∀ b' ≠ b, blockSize μ₀ b' = 1) →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (A : QueryAlg n q W (KSub n 2)) (T : ℕ),
        (kEqOrbitStrict (q := q) 2 μ₀).successProb A T ≤
          C * (1 / (n : ℝ) ^ 2 + (T : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
  intro cq hcq
  obtain ⟨C4, hC4, h44⟩ := proposition_4_4.{0, 0, u} cq hcq
  obtain ⟨C52, hC52, h52⟩ := theorem_5_2
  obtain ⟨C69, hC69, h69⟩ := theorem_6_9.{u, 0}
  refine ⟨(1 + C4 / cq) * (2 * C52 ^ 2 + 2 * C69 ^ 2 + 4), by positivity, ?_⟩
  intro n q _ hq μ₀ h₀ W _ _ A T
  obtain ⟨b₀, hP₀, hb1⟩ := isPair_block μ₀ h₀
  have hn2 : 2 ≤ n := by
    have := Finset.card_le_univ (blockSet μ₀ b₀)
    rw [hP₀.1, Fintype.card_fin] at this
    exact this
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hne1 : (orbit μ₀).Nonempty := ⟨μ₀, by
    simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨1, by
      unfold permPart
      ext x y
      simp only [Setoid.comap_rel]
      rfl⟩⟩
  obtain ⟨hdist, _⟩ := relaxedUniform_dist (q := q) (orbit μ₀) id (kEqCorrect 2) hne1
  have hdist' : (kEqOrbit (q := q) 2 μ₀).IsDistribution := hdist
  -- the knowledge bound (Theorem 6.9, transported)
  have hhl : IsHighlighted (μ₀, blockSet μ₀ b₀) := ⟨b₀, rfl⟩
  have hsing : ∀ b, blockSet (μ₀, blockSet μ₀ b₀).1 b ≠ (μ₀, blockSet μ₀ b₀).2 →
      blockSize (μ₀, blockSet μ₀ b₀).1 b = 1 := by
    intro b hb
    exact hb1 b (fun h => hb (h ▸ rfl))
  obtain ⟨h691, h692⟩ := h69 n q (μ₀, blockSet μ₀ b₀) hhl hP₀.1 hsing W (KSub n 2) A T
  have hδ : ‖app (liftA ((kEqOrbit (q := q) 2 μ₀).knowOp (kEqKS 2 (orbit μ₀)))) (A.psi' T)‖ ≤
      C69 * (T : ℝ) ^ ((3 : ℝ) / 2) / n := by
    rw [knowledge_transport μ₀ (blockSet μ₀ b₀) hP₀, ← h691]
    exact h692
  have hrelax_nonneg : 0 ≤ (kEqOrbit (q := q) 2 μ₀).successProb A T := by
    unfold HiddenProblem.successProb
    refine Finset.sum_nonneg (fun j _ => mul_nonneg (hdist'.1 j) ?_)
    exact Finset.sum_nonneg (fun ρ _ => by split_ifs <;> positivity)
  -- strict versus relaxed (Proposition 4.4)
  have hcard : (0 : ℝ) < (orbit μ₀).card := by exact_mod_cast hne1.card_pos
  have hsum1 : ∑ _μ : orbit μ₀, 1 / ((orbit μ₀).card : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
  have h44' := h44 n q hq (orbit μ₀) (KSub n 2) W (fun μ => id μ.1)
    (fun _ => 1 / ((orbit μ₀).card : ℝ)) (fun _ => by positivity) hsum1
    (fun μ ρ => kEqCorrect 2 μ.1 ρ) A T
  change (kEqOrbitStrict (q := q) 2 μ₀).successProb A T ≤
    (1 + C4 * (n : ℝ) ^ 2 / q) * (kEqOrbit (q := q) 2 μ₀).successProb A T at h44'
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hfac : 1 + C4 * (n : ℝ) ^ 2 / q ≤ 1 + C4 / cq := by
    have : (n : ℝ) ^ 2 / q ≤ 1 / cq := by
      rw [div_le_div_iff₀ hqR hcq]
      linarith
    have h2 : C4 * (n : ℝ) ^ 2 / q = C4 * ((n : ℝ) ^ 2 / q) := by ring
    have h3 : C4 / cq = C4 * (1 / cq) := by ring
    rw [h2, h3]
    have := mul_le_mul_of_nonneg_left this hC4.le
    linarith
  -- the relaxed bound (Lemma 3.18)
  have hx2 : ((T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (T : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hx0 : 0 ≤ (T : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hrel : (kEqOrbit (q := q) 2 μ₀).successProb A T ≤
      (2 * C52 ^ 2 + 2 * C69 ^ 2 + 4) * (1 / (n : ℝ) ^ 2 + (T : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
    set x := (T : ℝ) ^ ((3 : ℝ) / 2) with hxdef
    have hT0 : (0 : ℝ) ≤ (T : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
    have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have hsq : (C69 * x / n) ^ 2 = C69 ^ 2 * ((T : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      rw [div_pow, mul_pow, hx2]
      ring
    by_cases hT : 2 * T ≤ n
    · have hac : (kEqOrbit (q := q) 2 μ₀).IsACSub (C52 / n)
          (Submodule.map (Matrix.toEuclideanLin
            ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀))))) (Xle n q T)) := by
        rintro v ⟨φ, hφ, rfl⟩ ρ
        exact h52 n q μ₀ h₀ T hT ρ φ hφ
      have h318 := lemma_3_18 (kEqOrbit (q := q) 2 μ₀) hdist' (kEqKS 2 (orbit μ₀))
        (kEqKS_isKS μ₀) A T (C52 / n) (C69 * x / n) (by positivity) hac hδ
      have hsq2 : (C52 / n) ^ 2 = C52 ^ 2 * (1 / (n : ℝ) ^ 2) := by
        rw [div_pow]
        ring
      calc (kEqOrbit (q := q) 2 μ₀).successProb A T ≤ (C52 / n + C69 * x / n) ^ 2 := h318
        _ ≤ 2 * (C52 / n) ^ 2 + 2 * (C69 * x / n) ^ 2 := arith3 _ _
        _ = 2 * C52 ^ 2 * (1 / (n : ℝ) ^ 2) + 2 * C69 ^ 2 * ((T : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
            rw [hsq2, hsq]
            ring
        _ ≤ (2 * C52 ^ 2 + 2 * C69 ^ 2 + 4) * (1 / (n : ℝ) ^ 2 + (T : ℝ) ^ 3 / (n : ℝ) ^ 2) :=
            arith2 _ _ _ _ hn0 hT0
    · push_neg at hT
      have hac : (kEqOrbit (q := q) 2 μ₀).IsACSub 1
          (Submodule.map (Matrix.toEuclideanLin
            ((kEqOrbit (q := q) 2 μ₀).knowOp (Lminus (kEqKS 2 (orbit μ₀))))) (Xle n q T)) := by
        intro v _ ρ
        rw [one_mul]
        exact Mrho_contr _ ρ v
      have h318 := lemma_3_18 (kEqOrbit (q := q) 2 μ₀) hdist' (kEqKS 2 (orbit μ₀))
        (kEqKS_isKS μ₀) A T 1 (C69 * x / n) zero_le_one hac hδ
      have hT3 : (n : ℝ) ^ 2 ≤ 2 * (T : ℝ) ^ 3 := by
        have h1 : (n : ℝ) + 1 ≤ 2 * T := by exact_mod_cast (by omega : n + 1 ≤ 2 * T)
        have h2 : ((n : ℝ) + 1) ^ 3 ≤ (2 * (T : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1) (sq_nonneg (n : ℝ))]
      have h2le : (2 : ℝ) ≤ 4 * ((T : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith
      calc (kEqOrbit (q := q) 2 μ₀).successProb A T ≤ (1 + C69 * x / n) ^ 2 := h318
        _ ≤ 2 * 1 ^ 2 + 2 * (C69 * x / n) ^ 2 := arith3 _ _
        _ = 2 + 2 * (C69 * x / n) ^ 2 := by ring
        _ = 2 + 2 * C69 ^ 2 * ((T : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
            rw [hsq]
            ring
        _ ≤ (2 * C52 ^ 2 + 2 * C69 ^ 2 + 4) * (1 / (n : ℝ) ^ 2 + (T : ℝ) ^ 3 / (n : ℝ) ^ 2) :=
            arith1 _ _ _ _ hn0 hT0 h2le
  calc (kEqOrbitStrict (q := q) 2 μ₀).successProb A T
      ≤ (1 + C4 * (n : ℝ) ^ 2 / q) * (kEqOrbit (q := q) 2 μ₀).successProb A T := h44'
    _ ≤ (1 + C4 / cq) * (kEqOrbit (q := q) 2 μ₀).successProb A T :=
        mul_le_mul_of_nonneg_right hfac hrelax_nonneg
    _ ≤ (1 + C4 / cq) * ((2 * C52 ^ 2 + 2 * C69 ^ 2 + 4) *
          (1 / (n : ℝ) ^ 2 + (T : ℝ) ^ 3 / (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hrel (by positivity)
    _ = (1 + C4 / cq) * (2 * C52 ^ 2 + 2 * C69 ^ 2 + 4) *
          (1 / (n : ℝ) ^ 2 + (T : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
