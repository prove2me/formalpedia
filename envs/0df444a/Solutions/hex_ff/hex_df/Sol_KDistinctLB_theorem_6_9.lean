-- Prove2me | solution 1 for KDistinctLB.theorem_6_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:21:17.493492+00:00
-- url     : https://prove2.me/submissions/3c1ae8ff-fe6b-4967-8977-90f712365ee3

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_61.hex_b7.Thm_KDistinctLB_proposition_3_2
import Theorems.hex_0a.hex_fd.Thm_KDistinctLB_eq_3_30
import Theorems.hex_bc.hex_87.Thm_KDistinctLB_corollary_3_24
import Theorems.hex_01.hex_66.Thm_KDistinctLB_lemma_6_6
import Theorems.hex_be.hex_1e.Thm_KDistinctLB_lemma_6_8

open Classical

universe u v w

open KDistinctLB

namespace KD69

variable {n q : ℕ} [NeZero q]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]


lemma norm_liftA_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix κ ι ℂ) {W : Type*}
    [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ (ι × Reg n q W)) :
    ‖app (liftA K) ψ‖ ^ 2 = ∑ a : Reg n q W, ‖app K (WithLp.toLp 2 (fun x => ψ (x, a)))‖ ^ 2 := by
  have hco : ∀ (j : κ) (a : Reg n q W), app (liftA K) ψ (j, a) =
      app K (WithLp.toLp 2 (fun x => ψ (x, a))) j := by
    intro j a
    rw [app_apply, app_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single a]
    · simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro a' _ ha'
      simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha']
    · simp
  rw [norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [norm_sq_eq]
  simp only [hco]

lemma typeProb_plainUniform (Mc : Finset (Setoid (Fin n))) (μ : Mc) :
    (plainUniform (q := q) Mc).typeProb μ = 1 / (Mc.card : ℝ) := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [HiddenProblem.typeProb, plainUniform, relaxedUniform, relaxedProblem]
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, ZMod.card]
    have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks μ.1 := pow_pos hq _
    unfold numBlocks at hqn ⊢
    simp only [id]
    push_cast
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

lemma prob_plainUniform_nonneg (Mc : Finset (Setoid (Fin n))) :
    ∀ j, 0 ≤ (plainUniform (q := q) Mc).prob j := by
  intro j
  simp only [plainUniform, relaxedUniform, relaxedProblem]
  positivity


section Split

variable (μ : Setoid (Fin n)) (i : Fin n)

lemma blk_split_eq_iff (j k : Fin n) :
    blk (splitSetoid μ i) j = blk (splitSetoid μ i) k ↔ (blk μ j = blk μ k ∧ (j = i ↔ k = i)) := by
  simp only [blk, Quotient.eq]
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2

lemma blk_split_ne (j : Fin n) (hj : j ≠ i) : blk (splitSetoid μ i) j ≠ blk (splitSetoid μ i) i := by
  intro h
  rw [blk_split_eq_iff] at h
  exact hj (h.2.mpr rfl)

def proj : Quotient (splitSetoid μ i) → Quotient μ :=
  Quotient.lift (fun j => blk μ j) (fun a b h => Quotient.sound (Setoid.inf_iff_and.mp h).1)

lemma proj_blk (j : Fin n) : proj μ i (blk (splitSetoid μ i) j) = blk μ j := rfl

lemma blockSet_split_self : blockSet (splitSetoid μ i) (blk (splitSetoid μ i) i) = {i} := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨_, h⟩
    exact h.mpr rfl
  · rintro rfl
    exact ⟨rfl, Iff.rfl⟩

lemma blockSet_split_ne (j : Fin n) (hj : j ≠ i) :
    blockSet (splitSetoid μ i) (blk (splitSetoid μ i) j) = (blockSet μ (blk μ j)).erase i := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hk => hj (h2.mp hk), h1⟩
  · rintro ⟨hk, h1⟩
    exact ⟨h1, ⟨fun h => absurd h hk, fun h => absurd h hj⟩⟩

end Split

section Orbit

lemma permHPart_mul (π τ : Equiv.Perm (Fin n)) (h : HPart n) :
    permHPart (π * τ) h = permHPart π (permHPart τ h) := by
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  · simp only [Finset.map_map]
    rfl

lemma permHPart_splitOff (π : Equiv.Perm (Fin n)) (h : HPart n) (i : Fin n) :
    permHPart π (splitOff h i) = splitOff (permHPart π h) (π i) := by
  unfold permHPart permPart splitOff splitSetoid
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Setoid.inf_iff_and, Setoid.ker_def]
    have hx : (π.symm x = i) ↔ (x = π i) := Equiv.symm_apply_eq π
    have hy : (π.symm y = i) ↔ (y = π i) := Equiv.symm_apply_eq π
    simp only [decide_eq_decide, hx, hy]
  · simp only [Finset.map_erase]
    rfl

lemma mem_block_iff (h : HPart n) (hhl : IsHighlighted h) (i : Fin n) (hi : i ∈ h.2)
    (y : Fin n) : y ∈ h.2 ↔ h.1 y i := by
  obtain ⟨b, hb⟩ := hhl
  rw [hb] at hi ⊢
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [← hi, blk, blk, Quotient.eq]

lemma permHPart_swap_fix (h : HPart n) (hhl : IsHighlighted h) (a b : Fin n)
    (ha : a ∈ h.2) (hb : b ∈ h.2) : permHPart (Equiv.swap a b) h = h := by
  have hrel : ∀ x, h.1 (Equiv.swap a b x) x := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.swap_apply_left]
      exact ((mem_block_iff h hhl x ha b).mp hb)
    by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right]
      exact ((mem_block_iff h hhl x hb a).mp ha)
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Equiv.symm_swap]
    constructor
    · intro hxy
      exact h.1.trans (h.1.symm (hrel x)) (h.1.trans hxy (hrel y))
    · intro hxy
      exact h.1.trans (hrel x) (h.1.trans hxy (h.1.symm (hrel y)))
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxa : x = a
      · subst hxa
        rw [Equiv.swap_apply_left]
        exact hb
      by_cases hxb : x = b
      · subst hxb
        rw [Equiv.swap_apply_right]
        exact ha
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact hx
    · intro hy
      refine ⟨Equiv.swap a b y, ?_, Equiv.swap_apply_self _ _ _⟩
      by_cases hya : y = a
      · subst hya
        rw [Equiv.swap_apply_left]
        exact hb
      by_cases hyb : y = b
      · subst hyb
        rw [Equiv.swap_apply_right]
        exact ha
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact hy

lemma permHPart_one (h : HPart n) : permHPart 1 h = h := by
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel]
    rfl
  · ext y
    simp only [Finset.mem_map_equiv]
    rfl

lemma mem_horbit {h μ : HPart n} : μ ∈ horbit h ↔ ∃ π : Equiv.Perm (Fin n), permHPart π h = μ := by
  simp [horbit]

lemma isHighlighted_perm (π : Equiv.Perm (Fin n)) (h : HPart n) (hhl : IsHighlighted h) :
    IsHighlighted (permHPart π h) := by
  obtain ⟨b, hb⟩ := hhl
  induction b using Quotient.inductionOn with
  | h j =>
    refine ⟨blk (permPart π h.1) (π j), ?_⟩
    unfold permHPart
    rw [hb]
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, blockSet, Finset.mem_filter,
      Finset.mem_univ, true_and, blk, Quotient.eq]
    unfold permPart
    rw [Setoid.comap_rel, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hx
    · intro hy
      exact ⟨π.symm y, hy, Equiv.apply_symm_apply _ _⟩

lemma card_perm (π : Equiv.Perm (Fin n)) (h : HPart n) : (permHPart π h).2.card = h.2.card := by
  simp [permHPart]

lemma splitOff_mem_horbit (μ₂ : HPart n) (i : Fin n) (hhl : IsHighlighted μ₂) (hi : i ∈ μ₂.2)
    (μ : HPart n) (hμ : μ ∈ horbit μ₂) (i' : Fin n) (hi' : i' ∈ μ.2) :
    splitOff μ i' ∈ horbit (splitOff μ₂ i) := by
  obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
  simp only [permHPart, Finset.mem_map, Equiv.coe_toEmbedding] at hi'
  obtain ⟨j, hj, rfl⟩ := hi'
  rw [mem_horbit]
  refine ⟨π * Equiv.swap i j, ?_⟩
  rw [permHPart_mul, permHPart_splitOff (Equiv.swap i j), Equiv.swap_apply_left,
    permHPart_swap_fix μ₂ hhl i j hi hj, permHPart_splitOff]

lemma rel_iff_split (h : HPart n) (hhl : IsHighlighted h) (i : Fin n) (hi : i ∈ h.2) (x y : Fin n) :
    h.1 x y ↔ (splitSetoid h.1 i x y ∨ (x = i ∧ y ∈ h.2) ∨ (y = i ∧ x ∈ h.2)) := by
  have hB := mem_block_iff h hhl i hi
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · intro hxy
    by_cases hx : x = i
    · by_cases hy : y = i
      · left
        exact ⟨hxy, by simp [hx, hy]⟩
      · right; left
        subst hx
        exact ⟨rfl, (hB y).mpr (h.1.symm hxy)⟩
    · by_cases hy : y = i
      · right; right
        subst hy
        exact ⟨rfl, (hB x).mpr hxy⟩
      · left
        exact ⟨hxy, by simp [hx, hy]⟩
  · rintro (⟨hxy, _⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact hxy
    · exact h.1.symm ((hB y).mp hy)
    · exact (hB x).mp hx

lemma splitOff_inj (μ μ' : HPart n) (hhl : IsHighlighted μ) (hhl' : IsHighlighted μ')
    (i : Fin n) (hi : i ∈ μ.2) (hi' : i ∈ μ'.2) (heq : splitOff μ i = splitOff μ' i) : μ = μ' := by
  simp only [splitOff, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have hB : μ.2 = μ'.2 := by
    rw [← Finset.insert_erase hi, ← Finset.insert_erase hi', h2]
  refine Prod.ext ?_ hB
  ext x y
  rw [rel_iff_split μ hhl i hi, rel_iff_split μ' hhl' i hi', h1, hB]

end Orbit

noncomputable def singletons (μ : Setoid (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b => blockSet μ (blk μ b) = {b}

lemma mem_singletons (μ : Setoid (Fin n)) (b : Fin n) :
    b ∈ singletons μ ↔ blockSet μ (blk μ b) = {b} := by
  simp [singletons]

lemma singleton_rel (μ : Setoid (Fin n)) (b : Fin n) (hb : b ∈ singletons μ) (y : Fin n) :
    μ y b ↔ y = b := by
  rw [mem_singletons] at hb
  have : y ∈ blockSet μ (blk μ b) ↔ y ∈ ({b} : Finset (Fin n)) := by rw [hb]
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    blk, Quotient.eq] at this
  exact this

lemma card_singletons (μ : Setoid (Fin n)) : (singletons μ).card = numBlocksOfSize μ 1 := by
  unfold numBlocksOfSize
  refine Finset.card_bij (fun b _ => blk μ b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold blockSize
    rw [(mem_singletons μ b).mp hb, Finset.card_singleton]
  · intro b hb b' hb' h
    exact ((singleton_rel μ b hb b').mp (Quotient.eq.mp h.symm)).symm
  · intro B hB
    have hB2 : (blockSet μ B).card = 1 := (Finset.mem_filter.mp hB).2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB2
    have hbB : b ∈ blockSet μ B := by rw [hb]; exact Finset.mem_singleton_self b
    have hbB2 : blk μ b = B := (Finset.mem_filter.mp hbB).2
    refine ⟨b, ?_, hbB2⟩
    rw [mem_singletons, hbB2, hb]

lemma blockSet_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (j : Fin n) :
    blockSet (permPart π μ) (blk (permPart π μ) (π j)) = (blockSet μ (blk μ j)).map π.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, blockSet, Finset.mem_filter,
    Finset.mem_univ, true_and, blk, Quotient.eq]
  unfold permPart
  rw [Setoid.comap_rel, Equiv.symm_apply_apply]
  constructor
  · intro hy
    exact ⟨π.symm y, hy, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hx

lemma mem_singletons_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (b : Fin n)
    (hb : b ∈ singletons μ) : π b ∈ singletons (permPart π μ) := by
  rw [mem_singletons, blockSet_perm, (mem_singletons μ b).mp hb]
  simp

lemma singletons_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    singletons (permPart π μ) = (singletons μ).map π.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hy
    refine ⟨π.symm y, ?_, Equiv.apply_symm_apply _ _⟩
    have h := blockSet_perm π μ (π.symm y)
    rw [Equiv.apply_symm_apply, (mem_singletons _ y).mp hy] at h
    rw [mem_singletons]
    have h2 : (blockSet μ (blk μ (π.symm y))).map π.toEmbedding = ({π.symm y} : Finset (Fin n)).map
        π.toEmbedding := by
      rw [← h]
      simp
    exact Finset.map_injective _ h2
  · rintro ⟨x, hx, rfl⟩
    exact mem_singletons_perm π μ x hx

lemma permPart_mul (π τ : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    permPart (π * τ) μ = permPart π (permPart τ μ) := by
  unfold permPart
  ext x y
  simp only [Setoid.comap_rel, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

lemma permPart_swap_singletons (μ : Setoid (Fin n)) (b c : Fin n) (hb : b ∈ singletons μ)
    (hc : c ∈ singletons μ) : permPart (Equiv.swap b c) μ = μ := by
  unfold permPart
  ext x y
  simp only [Setoid.comap_rel, Equiv.symm_swap]
  have hbr := singleton_rel μ b hb
  have hcr := singleton_rel μ c hc
  -- relations with the two singletons
  have key : ∀ x y : Fin n, μ x y → μ (Equiv.swap b c x) (Equiv.swap b c y) := by
    intro x y hxy
    by_cases hxb : x = b
    · subst hxb
      have hy : y = x := (hbr y).mp (μ.symm hxy)
      subst hy
      exact μ.refl _
    by_cases hxc : x = c
    · subst hxc
      have hy : y = x := (hcr y).mp (μ.symm hxy)
      subst hy
      exact μ.refl _
    have hyb : y ≠ b := fun h => hxb ((hbr x).mp (h ▸ hxy))
    have hyc : y ≠ c := fun h => hxc ((hcr x).mp (h ▸ hxy))
    rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hyb hyc]
    exact hxy
  constructor
  · intro h
    have := key _ _ h
    simpa only [Equiv.swap_apply_self] using this
  · exact key x y

lemma mem_orbit {μ ν : Setoid (Fin n)} : ν ∈ orbit μ ↔ ∃ π : Equiv.Perm (Fin n), permPart π μ = ν := by
  simp [orbit]

noncomputable def nhs (μ : HPart n) : Finset (Fin n) := (singletons μ.1).filter (fun x => x ∉ μ.2)

lemma card_nhs_perm (π : Equiv.Perm (Fin n)) (μ : HPart n) :
    (nhs μ).card ≤ (nhs (permHPart π μ)).card := by
  refine Finset.card_le_card_of_injOn (fun x => π x) ?_ (fun x _ y _ hxy => π.injective hxy)
  intro x hx
  simp only [nhs, Finset.coe_filter, Set.mem_setOf_eq] at hx ⊢
  refine ⟨mem_singletons_perm π μ.1 x hx.1, ?_⟩
  simp only [permHPart, Finset.mem_map, Equiv.coe_toEmbedding, not_exists, not_and]
  intro y hy hyx
  rw [π.injective hyx] at hy
  exact hx.2 hy


lemma map_swap_fix (B : Finset (Fin n)) (x y : Fin n) (hx : x ∉ B) (hy : y ∉ B) :
    B.map (Equiv.swap x y).toEmbedding = B := by
  ext z
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwx : w ≠ x := fun h => hx (h ▸ hw)
    have hwy : w ≠ y := fun h => hy (h ▸ hw)
    rw [Equiv.swap_apply_of_ne_of_ne hwx hwy]
    exact hw
  · intro hz
    have hzx : z ≠ x := fun h => hx (h ▸ hz)
    have hzy : z ≠ y := fun h => hy (h ▸ hz)
    exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩


/-! ### Element distinctness: the two orbits -/

section ED

variable (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = 2)
  (hsing : ∀ b, blockSet h.1 b ≠ h.2 → blockSize h.1 b = 1) (m : Fin n) (hm : m ∈ h.2)
include hhl hk hsing hm

lemma split_singleton (x : Fin n) : x ∈ singletons (splitOff h m).1 := by
  rw [mem_singletons]
  by_cases hxm : x = m
  · subst hxm
    exact blockSet_split_self _ _
  · show blockSet (splitSetoid h.1 m) (blk (splitSetoid h.1 m) x) = {x}
    rw [blockSet_split_ne h.1 m x hxm]
    by_cases hxh : x ∈ h.2
    · obtain ⟨b, hb⟩ := hhl
      have hbx : blk h.1 x = b := by
        rw [hb] at hxh
        exact (Finset.mem_filter.mp hxh).2
      rw [hbx, ← hb]
      have h1 : (h.2.erase m).card = 1 := by rw [Finset.card_erase_of_mem hm, hk]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      have hxe : x ∈ h.2.erase m := Finset.mem_erase.mpr ⟨hxm, hxh⟩
      rw [hy] at hxe ⊢
      rw [Finset.mem_singleton.mp hxe]
    · have hne : blockSet h.1 (blk h.1 x) ≠ h.2 := by
        intro heq
        apply hxh
        rw [← heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have h1 := hsing _ hne
      unfold blockSize at h1
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      have hxy : x ∈ blockSet h.1 (blk h.1 x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [hy] at hxy
      rw [hy, ← Finset.mem_singleton.mp hxy]
      apply Finset.erase_eq_of_notMem
      rw [Finset.mem_singleton]
      exact Ne.symm hxm

lemma nhs_split_card : n - 1 ≤ (nhs (splitOff h m)).card := by
  obtain ⟨a, ha⟩ : ∃ a, h.2.erase m = {a} :=
    Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hm, hk])
  have hsub : Finset.univ.erase a ⊆ nhs (splitOff h m) := by
    intro x hx
    have hxa : x ≠ a := Finset.ne_of_mem_erase hx
    simp only [nhs, Finset.mem_filter]
    refine ⟨split_singleton h hhl hk hsing m hm x, ?_⟩
    show x ∉ h.2.erase m
    rw [ha, Finset.mem_singleton]
    exact hxa
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma count_ED : (horbit (splitOff h m)).card * (n - 1) ≤ 2 * (horbit h).card := by
  set P := ((horbit h) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => p.2 ∈ p.1.2) with hPdef
  set Q := ((horbit (splitOff h m)) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p => p.2 ∈ nhs p.1) with hQdef
  have hP : P.card = 2 * (horbit h).card := by
    rw [hPdef, Finset.card_filter, Finset.sum_product]
    have hin : ∀ μ ∈ horbit h, (∑ i : Fin n, if (μ, i).2 ∈ (μ, i).1.2 then 1 else 0) = 2 := by
      intro μ hμ
      rw [← Finset.card_filter]
      have : (Finset.univ.filter (fun i : Fin n => (μ, i).2 ∈ (μ, i).1.2)) = μ.2 := by
        ext i
        simp
      rw [this]
      obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
      rw [card_perm, hk]
    rw [Finset.sum_congr rfl hin, Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ : (horbit (splitOff h m)).card * (n - 1) ≤ Q.card := by
    rw [hQdef, Finset.card_filter, Finset.sum_product]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun ν hν => ?_)
    rw [← Finset.card_filter]
    have : (Finset.univ.filter (fun i : Fin n => (ν, i).2 ∈ nhs (ν, i).1)) = nhs ν := by
      ext i
      simp
    rw [this]
    obtain ⟨π, rfl⟩ := mem_horbit.mp hν
    exact (nhs_split_card h hhl hk hsing m hm).trans (card_nhs_perm π _)
  have hQP : Q.card ≤ P.card := by
    refine Finset.card_le_card_of_surjOn (fun p => (splitOff p.1 p.2, p.2)) ?_
    rintro ⟨ν, x⟩ hq
    rw [hQdef, Finset.coe_filter] at hq
    obtain ⟨hνx, hx⟩ := hq
    have hν : ν ∈ horbit (splitOff h m) := (Finset.mem_product.mp hνx).1
    obtain ⟨π, rfl⟩ := mem_horbit.mp hν
    have hν' : permHPart π (splitOff h m) = splitOff (permHPart π h) (π m) := by
      rw [permHPart_splitOff]
    have hm'nhs : π m ∈ nhs (permHPart π (splitOff h m)) := by
      rw [hν']
      simp only [nhs, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_singletons]
        exact blockSet_split_self _ _
      · show π m ∉ (permHPart π h).2.erase (π m)
        exact Finset.notMem_erase _ _
    have hx' : x ∈ nhs (permHPart π (splitOff h m)) := hx
    have hfix : permHPart (Equiv.swap x (π m)) (permHPart π (splitOff h m)) =
        permHPart π (splitOff h m) := by
      simp only [nhs, Finset.mem_filter] at hm'nhs hx'
      refine Prod.ext ?_ ?_
      · exact permPart_swap_singletons _ x (π m) hx'.1 hm'nhs.1
      · exact map_swap_fix _ x (π m) hx'.2 hm'nhs.2
    refine ⟨(permHPart (Equiv.swap x (π m) * π) h, x), ?_, ?_⟩
    · rw [hPdef, Finset.coe_filter]
      refine ⟨Finset.mem_product.mpr ⟨mem_horbit.mpr ⟨_, rfl⟩, Finset.mem_univ _⟩, ?_⟩
      show x ∈ h.2.map (Equiv.swap x (π m) * π).toEmbedding
      rw [Finset.mem_map]
      exact ⟨m, hm, by simp⟩
    · show (splitOff (permHPart (Equiv.swap x (π m) * π) h) x, x) =
        (permHPart π (splitOff h m), x)
      have hσm : (Equiv.swap x (π m) * π) m = x := by simp
      have e1 : splitOff (permHPart (Equiv.swap x (π m) * π) h) x =
          splitOff (permHPart (Equiv.swap x (π m) * π) h) ((Equiv.swap x (π m) * π) m) := by
        rw [hσm]
      rw [e1, ← permHPart_splitOff, permHPart_mul, hfix]
  rw [← hP]
  exact hQ.trans hQP

end ED

/-! ### Analytic ingredients -/

lemma lift68 {W : Type*} [Fintype W] [DecidableEq W] (μo : Setoid (Fin n)) (a : Fin n)
    (ha : blockSet μo (blk μo a) = {a}) (t : ℕ) (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W))
    (hψ : InTensor (Xle n q t) ψ) :
    (numBlocksOfSize μo 1 : ℝ) *
        ‖app (liftA ((hlUniform (q := q) (horbit (μo, {a}))).knowOp
          (hlKS (horbit (μo, {a}))))) ψ‖ ^ 2 ≤
      t * ‖app (liftA (plainUniform (q := q) (orbit μo)).Ups) ψ‖ ^ 2 := by
  rw [norm_liftA_sq, norm_liftA_sq, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun w _ => lemma_6_8 μo a ha t _ (hψ w))

lemma plainUniform_dist (Mc : Finset (Setoid (Fin n))) (hMc : Mc.Nonempty) :
    (plainUniform (q := q) Mc).IsDistribution ∧ (plainUniform (q := q) Mc).TypesPos := by
  have hc : (0 : ℝ) < Mc.card := by exact_mod_cast hMc.card_pos
  refine ⟨⟨prob_plainUniform_nonneg Mc, ?_⟩, fun μ => by
    rw [typeProb_plainUniform]
    exact one_div_pos.mpr hc⟩
  have hsum : ∑ j, (plainUniform (q := q) Mc).prob j =
      ∑ μ, (plainUniform (q := q) Mc).typeProb μ := by
    simp only [HiddenProblem.typeProb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single ((plainUniform (q := q) Mc).typ j)]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · simp
  rw [hsum]
  simp only [typeProb_plainUniform, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul]
  field_simp

lemma hlKS_isKS (Mc : Finset (HPart n)) (hne : ∀ μ ∈ Mc, μ.2.Nonempty) :
    IsKnowledgeSystem (hlKS Mc) := by
  intro μ
  refine ⟨?_, ?_⟩
  · intro h0
    have h0' : μ.1.2 ⊆ ∅ := h0
    exact (hne μ.1 μ.2).ne_empty (Finset.subset_empty.mp h0')
  · intro S S' hSS' hS
    have hS' : μ.1.2 ⊆ S := hS
    exact hS'.trans hSS'

end KD69

namespace KD69

variable {n q : ℕ} [NeZero q]

/-- The same unitaries with a trivial measurement whose outcomes are `Finset (Fin n)`. -/
noncomputable def retarget {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]
    (A : QueryAlg n q W R) : QueryAlg n q W (Finset (Fin n)) where
  init := A.init
  init_norm := A.init_norm
  U := A.U
  meas := fun ρ => if ρ = ∅ then 1 else 0
  meas_orth := by
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun ρ ρ' hρ => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Matrix.isHermitian_one
      · exact Matrix.isHermitian_zero
    · dsimp only
      split_ifs <;> simp
    · by_cases h1 : ρ = ∅
      · have h2 : ρ' ≠ ∅ := fun h2 => hρ (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
    · rw [Finset.sum_ite_eq']
      simp

lemma mem_orbit_self (μ : Setoid (Fin n)) : μ ∈ orbit μ :=
  mem_orbit.mpr ⟨1, congrArg Prod.fst (permHPart_one (μ, ∅))⟩

lemma retarget_psi {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]
    (A : QueryAlg n q W R) (t : ℕ) : (retarget A).psi t = A.psi t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show app combOracleX (app (onA ((retarget A).U t : Matrix _ _ ℂ)) ((retarget A).psi t)) =
      app combOracleX (app (onA (A.U t : Matrix _ _ ℂ)) (A.psi t))
    rw [ih]
    rfl

lemma retarget_psi' {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]
    (A : QueryAlg n q W R) (t : ℕ) : (retarget A).psi' t = A.psi' t := by
  show app (onA ((retarget A).U t : Matrix _ _ ℂ)) ((retarget A).psi t) =
    app (onA (A.U t : Matrix _ _ ℂ)) (A.psi t)
  rw [retarget_psi]
  rfl

end KD69

open KD69 in
/-- **Theorem 6.9** (Element Distinctness, Query Gain; arXiv:2604.05133v2, p. 39). -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n q : ℕ) [NeZero q],
      ∀ h : HPart n, IsHighlighted h → h.2.card = 2 →
        (∀ b, blockSet h.1 b ≠ h.2 → blockSize h.1 b = 1) →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (R : Type v) [Fintype R]
        (A : QueryAlg n q W R) (t : ℕ),
        ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) (A.psi t)‖ =
            ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) (A.psi' t)‖ ∧
          ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) (A.psi t)‖ ≤
            C * (t : ℝ) ^ ((3 : ℝ) / 2) / n := by
  refine ⟨4, by norm_num, ?_⟩
  intro n q _ h hhl hk hsing W _ _ R _ A0 t
  rw [← retarget_psi A0 t, ← retarget_psi' A0 t]
  set A := retarget A0 with hAdef
  have hKS : IsKnowledgeSystem (hlKS (horbit h)) := hlKS_isKS _ (fun μ hμ => by
    obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
    exact Finset.card_pos.mp (by rw [card_perm, hk]; norm_num))
  have h324 := corollary_3_24 (hlUniform (q := q) (horbit h)) (hlKS (horbit h)) hKS A t
  refine ⟨h324.1.symm, ?_⟩
  have hn2 : 2 ≤ n := by
    have := Finset.card_le_univ h.2
    rw [Fintype.card_fin] at this
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hne : h.2.Nonempty := Finset.card_pos.mp (by omega)
  have hm : h.2.max' hne ∈ h.2 := Finset.max'_mem _ _
  set m := h.2.max' hne with hmdef
  obtain ⟨a, ha⟩ : ∃ a, h.2.erase m = {a} :=
    Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hm, hk])
  have hμ₁ : splitOff h m = ((splitOff h m).1, {a}) := Prod.ext rfl ha
  have ha1 : blockSet (splitOff h m).1 (blk (splitOff h m).1 a) = {a} :=
    (mem_singletons _ a).mp (split_singleton h hhl hk hsing m hm a)
  have hn1 : (numBlocksOfSize (splitOff h m).1 1 : ℝ) = n := by
    rw [← card_singletons]
    have : singletons (splitOff h m).1 = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      exact split_singleton h hhl hk hsing m hm x
    rw [this, Finset.card_univ, Fintype.card_fin]
  set Mo := orbit (splitOff h m).1 with hMo
  have hMo_mem : (splitOff h m).1 ∈ Mo := mem_orbit_self _
  obtain ⟨hdist, hpos⟩ := plainUniform_dist (q := q) Mo ⟨_, hMo_mem⟩
  -- level-one knowledge (Lemma 6.8)
  have hlev1 : ∀ (j : ℕ) (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)),
      InTensor (Xle n q j) ψ → ‖app (liftA (plainUniform (q := q) Mo).Ups) ψ‖ = 1 →
      ‖app (liftA ((hlUniform (q := q) (horbit (splitOff h m))).knowOp
        (hlKS (horbit (splitOff h m))))) ψ‖ ≤ Real.sqrt j / Real.sqrt n := by
    intro j ψ hψ hone
    have := lift68 (splitOff h m).1 a ha1 j ψ hψ
    rw [← hμ₁, hone, hn1] at this
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hnR)]
    rw [← Real.sqrt_sq (norm_nonneg (app (liftA ((hlUniform (q := q) (horbit (splitOff h m))).knowOp
        (hlKS (horbit (splitOff h m))))) ψ)), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    linarith
  -- orbit sizes
  have hcount := count_ED h hhl hk hsing m hm
  have hM2pos : (0 : ℝ) < (horbit h).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨h, mem_horbit.mpr ⟨1, permHPart_one h⟩⟩
  have hratio : ((horbit (splitOff h m)).card : ℝ) / (horbit h).card ≤ 4 / n := by
    rw [div_le_div_iff₀ hM2pos hnR]
    have h1 : ((horbit (splitOff h m)).card : ℝ) * ((n : ℝ) - 1) ≤ 2 * (horbit h).card := by
      have hc' : (((horbit (splitOff h m)).card * (n - 1) : ℕ) : ℝ) ≤
          ((2 * (horbit h).card : ℕ) : ℝ) := by exact_mod_cast hcount
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hc'
      linarith
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hM1 : (0 : ℝ) ≤ (horbit (splitOff h m)).card := Nat.cast_nonneg _
    nlinarith
  -- one step (Lemma 6.6)
  have hstep : ∀ (j : ℕ) (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)),
      InTensor (Xle n q j) ψ → ‖app (liftA (plainUniform (q := q) Mo).Ups) ψ‖ = 1 →
      ‖app ((hlUniform (q := q) (horbit h)).psiDel (W := W) (hlKS (horbit h))) ψ‖ ≤
        2 * Real.sqrt j / n := by
    intro j ψ hψ hone
    have h66 := lemma_6_6 (q := q) h (splitOff h m) m hhl ⟨by omega, hm, rfl⟩ ψ
    have hl := hlev1 j ψ hψ hone
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
    have hsnpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
    have h4 : Real.sqrt (4 / n) = 2 / Real.sqrt n := by
      rw [Real.sqrt_div' 4 hnR.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc ‖app ((hlUniform (q := q) (horbit h)).psiDel (W := W) (hlKS (horbit h))) ψ‖
        ≤ Real.sqrt (((horbit (splitOff h m)).card : ℝ) / (horbit h).card) *
          ‖app (liftA ((hlUniform (q := q) (horbit (splitOff h m))).knowOp
            (hlKS (horbit (splitOff h m))))) ψ‖ := h66
      _ ≤ Real.sqrt (4 / n) * (Real.sqrt j / Real.sqrt n) :=
          mul_le_mul (Real.sqrt_le_sqrt hratio) hl (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt j / n := by
          rw [h4, div_mul_div_comm, hsn]
  -- summing (Corollary 3.24)
  have hbound : ∀ j ∈ Finset.range t,
      ‖app ((hlUniform (q := q) (horbit h)).psiDel (W := W) (hlKS (horbit h))) (A.psi' j)‖ +
        ‖app ((hlUniform (q := q) (horbit h)).psiDel (W := W) (hlKS (horbit h))) (A.psi (j + 1))‖ ≤
        4 * Real.sqrt t / n := by
    intro j hj
    have hjt : j < t := Finset.mem_range.mp hj
    have e1 := eq_3_30 (plainUniform (q := q) Mo) hdist hpos A ⟨_, hMo_mem⟩ j
    have e2 := eq_3_30 (plainUniform (q := q) Mo) hdist hpos A ⟨_, hMo_mem⟩ (j + 1)
    have p1 := proposition_3_2 A j
    have p2 := proposition_3_2 A (j + 1)
    have b1 := hstep j (A.psi' j) p1.2 e1.2.2.1
    have b2 := hstep (j + 1) (A.psi (j + 1)) p2.1 e2.1
    have s1 : Real.sqrt j ≤ Real.sqrt t := Real.sqrt_le_sqrt (by exact_mod_cast hjt.le)
    have s2 : Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ Real.sqrt t :=
      Real.sqrt_le_sqrt (by exact_mod_cast hjt)
    calc _ ≤ 2 * Real.sqrt j / n + 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) / n := add_le_add b1 b2
      _ ≤ 2 * Real.sqrt t / n + 2 * Real.sqrt t / n := by gcongr
      _ = 4 * Real.sqrt t / n := by ring
  have h32 : (t : ℝ) ^ ((3 : ℝ) / 2) = t * Real.sqrt t := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add' (Nat.cast_nonneg _) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  calc ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) (A.psi t)‖
      ≤ ∑ j ∈ Finset.range t,
          (‖app ((hlUniform (q := q) (horbit h)).psiDel (W := W) (hlKS (horbit h))) (A.psi' j)‖ +
          ‖app ((hlUniform (q := q) (horbit h)).psiDel (W := W) (hlKS (horbit h)))
            (A.psi (j + 1))‖) := h324.2
    _ ≤ ∑ j ∈ Finset.range t, 4 * Real.sqrt t / n := Finset.sum_le_sum hbound
    _ = t * (4 * Real.sqrt t / n) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 4 * (t : ℝ) ^ ((3 : ℝ) / 2) / n := by
        rw [h32]
        ring
