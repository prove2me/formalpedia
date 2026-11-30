-- Prove2me | solution 1 for Montgomery.gadget_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:48:45.763981+00:00
-- url     : https://prove2.me/submissions/09e85347-7a61-4c4d-acd0-1dd10f31ba11

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Theorems.hex_05.hex_5b.Thm_Montgomery_ind_pos
public import Theorems.hex_8e.hex_b9.Thm_Montgomery_ind_neg
public import Theorems.hex_5c.hex_45.Thm_Montgomery_ind_nonneg
public import Theorems.hex_43.hex_67.Thm_Montgomery_ind_and
public import Theorems.hex_b5.hex_d6.Thm_Montgomery_ind_mem_insert
public import Theorems.hex_6e.hex_0e.Thm_Montgomery_load_single_of_mem
public import Theorems.hex_4d.hex_f1.Thm_Montgomery_total_single_of_mem
public import Theorems.hex_3c.hex_1b.Thm_Montgomery_single_apply_eq_ind
public import Theorems.hex_f9.hex_8b.Thm_Montgomery_sum_ind_eq_le_one
public import Theorems.hex_94.hex_55.Thm_Montgomery_abs_avg_le
public import Theorems.hex_4e.hex_11.Thm_Montgomery_inv_card_le
public import Theorems.hex_14.hex_12.Thm_Montgomery_Dense_pos
public import Theorems.hex_46.hex_66.Thm_Montgomery_card_cl_meet_le
public import Theorems.hex_60.hex_25.Thm_Montgomery_card_sdiff_nbrIn_le
public import Theorems.hex_be.hex_a8.Thm_Montgomery_cl_univ
public import Theorems.hex_cf.hex_79.Thm_Montgomery_k_le_mul_k_erase
public import Theorems.hex_4d.hex_61.Thm_Montgomery_k_pos
public import Theorems.hex_1b.hex_a6.Thm_Montgomery_load_add
public import Theorems.hex_f8.hex_ad.Thm_Montgomery_load_smul
public import Theorems.hex_d5.hex_01.Thm_Montgomery_load_sub
public import Theorems.hex_4b.hex_32.Thm_Montgomery_load_sum
public import Theorems.hex_49.hex_69.Thm_Montgomery_mem_cl_iff
public import Theorems.hex_f7.hex_4f.Thm_Montgomery_total_add
public import Theorems.hex_b0.hex_94.Thm_Montgomery_total_smul
public import Theorems.hex_99.hex_bb.Thm_Montgomery_total_sub
public import Theorems.hex_62.hex_fa.Thm_Montgomery_total_sum


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} (hD : Dense G part n (1 / (16 * (r : ℝ)))) {i j : Fin r}
    {v v' u₁ u₂ : V} (hij : i ≠ j) (hv : part v = i) (hv' : part v' = i) (hu₁ : part u₁ = j)
    (hu₂ : part u₂ = j) (hvv' : v ≠ v') (huu : u₁ ≠ u₂) (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂)
    (h₃ : G.Adj v' u₁) (h₄ : G.Adj v' u₂) :
    ∃ ψ : Finset V → ℝ, total r G ψ = 0 ∧
      (∀ p q, load r G ψ p q = target₂ v v' u₁ u₂ p q) ∧
      ∀ K ∈ G.cliqueFinset r,
        |ψ K| ≤ if #(K ∩ {v, v', u₁, u₂}) = 2 then (2 : ℝ) * n ^ 2 / k G part univ else 0 := by
  have hG := hD.partite
  have hn : 0 < n := hD.pos v
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrpos : 0 < r := Fin.pos i
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hδ0 : (0 : ℝ) ≤ 1 / (16 * (r : ℝ)) := by positivity
  have hδr : 1 / (16 * (r : ℝ)) * r = 1 / 16 := by field_simp
  have hδr' : 1 / (16 * (r : ℝ)) * r ≤ 1 / 2 := by rw [hδr]; norm_num
  have hk : (0 : ℝ) < k G part univ := by exact_mod_cast k_pos hD hδr' hn univ
  -- the parts and the special vertices
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), J = (univ.erase i).erase j := ⟨_, rfl⟩
  have hmemJ : ∀ l, l ∈ J ↔ l ≠ i ∧ l ≠ j := by
    intro l
    rw [hJ, mem_erase, mem_erase]
    simp only [mem_univ, and_true]
    tauto
  obtain ⟨X, hX⟩ : ∃ X : Finset V, X = {v, v', u₁, u₂} := ⟨_, rfl⟩
  have hvu₁ : v ≠ u₁ := fun h => hij (by rw [← hv, ← hu₁, h])
  have hvu₂ : v ≠ u₂ := fun h => hij (by rw [← hv, ← hu₂, h])
  have hv'u₁ : v' ≠ u₁ := fun h => hij (by rw [← hv', ← hu₁, h])
  have hv'u₂ : v' ≠ u₂ := fun h => hij (by rw [← hv', ← hu₂, h])
  -- the family `ℋ`
  obtain ⟨ℋ, hℋ⟩ : ∃ ℋ : Finset (Finset V), ℋ = {A ∈ cl G part J |
      ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ G.Adj u₁ a ∧ G.Adj u₂ a} := ⟨_, rfl⟩
  have hmemℋ : ∀ A, A ∈ ℋ ↔ A ∈ cl G part J ∧
      ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ G.Adj u₁ a ∧ G.Adj u₂ a := by
    intro A
    rw [hℋ, mem_filter]
  have hApart : ∀ A ∈ ℋ, ∀ a ∈ A, part a ∈ J := by
    intro A hA a ha
    have := ((mem_cl_iff hG).1 ((hmemℋ A).1 hA).1).2
    rw [← this]
    exact mem_image_of_mem part ha
  have hAX : ∀ A ∈ ℋ, ∀ a ∈ A, a ∉ X := by
    intro A hA a ha haX
    have h := (hmemJ _).1 (hApart A hA a ha)
    rw [hX] at haX
    simp only [mem_insert, mem_singleton] at haX
    rcases haX with rfl | rfl | rfl | rfl
    exacts [h.1 hv, h.1 hv', h.2 hu₁, h.2 hu₂]
  have hxX : ∀ x, (x = v ∨ x = v') → x ∈ X := by
    rintro x (rfl | rfl) <;> simp [hX]
  have hyX : ∀ y, (y = u₁ ∨ y = u₂) → y ∈ X := by
    rintro y (rfl | rfl) <;> simp [hX]
  have hxy : ∀ x y, (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) → x ≠ y := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> assumption
  -- the four cliques
  have hTmem : ∀ A ∈ ℋ, ∀ x y, (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) →
      insert x (insert y A) ∈ G.cliqueFinset r := by
    intro A hA x y hx hy
    have hA' := (hmemℋ A).1 hA
    have hAc := (mem_cl_iff hG).1 hA'.1
    have hxyadj : G.Adj x y := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption
    have hxa : ∀ a ∈ A, G.Adj x a := fun a ha => by
      rcases hx with rfl | rfl
      exacts [(hA'.2 a ha).1, (hA'.2 a ha).2.1]
    have hya : ∀ a ∈ A, G.Adj y a := fun a ha => by
      rcases hy with rfl | rfl
      exacts [(hA'.2 a ha).2.2.1, (hA'.2 a ha).2.2.2]
    have hpx : part x = i := by rcases hx with rfl | rfl <;> assumption
    have hpy : part y = j := by rcases hy with rfl | rfl <;> assumption
    rw [← cl_univ hG, mem_cl_iff hG]
    constructor
    · have c1 : G.IsClique (insert y (A : Set V)) := hAc.1.insert fun b hb _ => hya b hb
      have c2 : G.IsClique (insert x (insert y (A : Set V))) := c1.insert fun b hb _ => by
        rcases hb with rfl | hb
        exacts [hxyadj, hxa b hb]
      rw [coe_insert, coe_insert]
      exact c2
    · rw [image_insert, image_insert, hAc.2, hpx, hpy]
      refine eq_univ_of_forall fun l => ?_
      by_cases h1 : l = i
      · simp [h1]
      by_cases h2 : l = j
      · simp [h2]
      simp [(hmemJ l).2 ⟨h1, h2⟩]
  have hind : ∀ A ∈ ℋ, ∀ x y, (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) → ∀ p,
      ind (p ∈ insert x (insert y A)) = ind (p = x) + ind (p = y) + ind (p ∈ A) := by
    intro A hA x y hx hy p
    have hxA : x ∉ A := fun h => hAX A hA x h (hxX x hx)
    have hyA : y ∉ A := fun h => hAX A hA y h (hyX y hy)
    rw [ind_mem_insert (by simp [hxy x y hx hy, hxA]), ind_mem_insert hyA]
    ring
  -- the weighting
  let ψA : Finset V → Finset V → ℝ := fun A =>
    Pi.single (insert v (insert u₁ A)) 1 + Pi.single (insert v' (insert u₂ A)) 1 -
      Pi.single (insert v (insert u₂ A)) 1 - Pi.single (insert v' (insert u₁ A)) 1
  have hload : ∀ A ∈ ℋ, ∀ p q, load r G (ψA A) p q = target₂ v v' u₁ u₂ p q := by
    intro A hA p q
    simp only [ψA, load_sub, load_add]
    rw [load_single_of_mem (hTmem A hA v u₁ (Or.inl rfl) (Or.inl rfl)),
      load_single_of_mem (hTmem A hA v' u₂ (Or.inr rfl) (Or.inr rfl)),
      load_single_of_mem (hTmem A hA v u₂ (Or.inl rfl) (Or.inr rfl)),
      load_single_of_mem (hTmem A hA v' u₁ (Or.inr rfl) (Or.inl rfl)),
      hind A hA v u₁ (Or.inl rfl) (Or.inl rfl) p, hind A hA v u₁ (Or.inl rfl) (Or.inl rfl) q,
      hind A hA v' u₂ (Or.inr rfl) (Or.inr rfl) p, hind A hA v' u₂ (Or.inr rfl) (Or.inr rfl) q,
      hind A hA v u₂ (Or.inl rfl) (Or.inr rfl) p, hind A hA v u₂ (Or.inl rfl) (Or.inr rfl) q,
      hind A hA v' u₁ (Or.inr rfl) (Or.inl rfl) p, hind A hA v' u₁ (Or.inr rfl) (Or.inl rfl) q]
    unfold target₂
    ring
  have htotal : ∀ A ∈ ℋ, total r G (ψA A) = 0 := by
    intro A hA
    simp only [ψA, total_sub, total_add]
    rw [total_single_of_mem (hTmem A hA v u₁ (Or.inl rfl) (Or.inl rfl)),
      total_single_of_mem (hTmem A hA v' u₂ (Or.inr rfl) (Or.inr rfl)),
      total_single_of_mem (hTmem A hA v u₂ (Or.inl rfl) (Or.inr rfl)),
      total_single_of_mem (hTmem A hA v' u₁ (Or.inr rfl) (Or.inl rfl))]
    norm_num
  -- each `ψ_A` is supported on cliques `K` with `A = K \ X` and `#(K ∩ X) = 2`
  have hbound : ∀ A ∈ ℋ, ∀ K : Finset V, |ψA A K| ≤ ind (A = K \ X ∧ #(K ∩ X) = 2) := by
    intro A hA K
    have hdisj : Disjoint A X := disjoint_left.2 fun a ha => hAX A hA a ha
    have key : ∀ x y, (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) → K = insert x (insert y A) →
        ind (A = K \ X ∧ #(K ∩ X) = 2) = 1 := by
      intro x y hx hy hK
      subst hK
      apply ind_pos
      constructor
      · rw [insert_sdiff_of_mem _ (hxX x hx), insert_sdiff_of_mem _ (hyX y hy),
          sdiff_eq_self_of_disjoint hdisj]
      · rw [insert_inter_of_mem (hxX x hx), insert_inter_of_mem (hyX y hy),
          disjoint_iff_inter_eq_empty.1 hdisj, insert_empty, card_pair (hxy x y hx hy)]
    have hTinj : ∀ x y x' y', (x = v ∨ x = v') → (y = u₁ ∨ y = u₂) → (x' = v ∨ x' = v') →
        (y' = u₁ ∨ y' = u₂) → insert x (insert y A) = insert x' (insert y' A) →
          x = x' ∧ y = y' := by
      intro x y x' y' hx hy hx' hy' h
      have h1 : x ∈ insert x' (insert y' A) := h ▸ mem_insert_self _ _
      have h2 : y ∈ insert x' (insert y' A) := h ▸ mem_insert_of_mem (mem_insert_self _ _)
      simp only [mem_insert] at h1 h2
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hxy x y' hx hy') (by simp)
        · exact absurd (hxX x hx) (hAX A hA x h1)
      · rcases h2 with h2 | h2 | h2
        · exact absurd h2.symm (hxy x' y hx' hy)
        · exact h2
        · exact absurd (hyX y hy) (hAX A hA y h2)
    simp only [ψA, Pi.add_apply, Pi.sub_apply, single_apply_eq_ind]
    by_cases e1 : K = insert v (insert u₁ A)
    · have n2 : ¬ K = insert v' (insert u₂ A) := fun h =>
        hvv' (hTinj _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (e1.symm.trans h)).1
      have n3 : ¬ K = insert v (insert u₂ A) := fun h =>
        huu (hTinj _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (e1.symm.trans h)).2
      have n4 : ¬ K = insert v' (insert u₁ A) := fun h =>
        hvv' (hTinj _ _ _ _ (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (e1.symm.trans h)).1
      rw [ind_pos e1, ind_neg n2, ind_neg n3, ind_neg n4,
        key v u₁ (Or.inl rfl) (Or.inl rfl) e1]
      norm_num
    by_cases e2 : K = insert v' (insert u₂ A)
    · have n3 : ¬ K = insert v (insert u₂ A) := fun h =>
        hvv' (hTinj _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
          (e2.symm.trans h)).1.symm
      have n4 : ¬ K = insert v' (insert u₁ A) := fun h =>
        huu (hTinj _ _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
          (e2.symm.trans h)).2.symm
      rw [ind_neg e1, ind_pos e2, ind_neg n3, ind_neg n4,
        key v' u₂ (Or.inr rfl) (Or.inr rfl) e2]
      norm_num
    by_cases e3 : K = insert v (insert u₂ A)
    · have n4 : ¬ K = insert v' (insert u₁ A) := fun h =>
        hvv' (hTinj _ _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (e3.symm.trans h)).1
      rw [ind_neg e1, ind_neg e2, ind_pos e3, ind_neg n4,
        key v u₂ (Or.inl rfl) (Or.inr rfl) e3]
      norm_num
    by_cases e4 : K = insert v' (insert u₁ A)
    · rw [ind_neg e1, ind_neg e2, ind_neg e3, ind_pos e4,
        key v' u₁ (Or.inr rfl) (Or.inl rfl) e4]
      norm_num
    rw [ind_neg e1, ind_neg e2, ind_neg e3, ind_neg e4]
    simpa using ind_nonneg _
  -- `ℋ` is large
  have hcard : (k G part univ : ℝ) / (2 * n ^ 2) ≤ #ℋ := by
    obtain ⟨B, hB⟩ : ∃ B : Finset V, B = (univ.filter fun z => ¬ (G.Adj v z ∧ G.Adj v' z ∧
        G.Adj u₁ z ∧ G.Adj u₂ z)) := ⟨_, rfl⟩
    have hBl : ∀ l ∈ J, (#{z ∈ B | part z = l} : ℝ) ≤ (4 * (1 / (16 * (r : ℝ)))) * n := by
      intro l hl
      have hl' := (hmemJ l).1 hl
      have hsub : {z ∈ B | part z = l} ⊆ (P part l \ nbrIn G part v l) ∪
          (P part l \ nbrIn G part v' l) ∪ (P part l \ nbrIn G part u₁ l) ∪
          (P part l \ nbrIn G part u₂ l) := by
        intro z hz
        rw [hB] at hz
        simp only [mem_filter, mem_univ, true_and] at hz
        obtain ⟨hbad, hzl⟩ := hz
        simp only [mem_union, mem_sdiff, P, nbrIn, mem_filter, mem_univ, true_and, hzl,
          and_true]
        tauto
      have e1 : #((P part l \ nbrIn G part v l) ∪ (P part l \ nbrIn G part v' l) ∪
          (P part l \ nbrIn G part u₁ l) ∪ (P part l \ nbrIn G part u₂ l)) ≤
          #(P part l \ nbrIn G part v l) + #(P part l \ nbrIn G part v' l) +
            #(P part l \ nbrIn G part u₁ l) + #(P part l \ nbrIn G part u₂ l) := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
      have b1 := card_sdiff_nbrIn_le hD v l (by rw [hv]; exact hl'.1)
      have b2 := card_sdiff_nbrIn_le hD v' l (by rw [hv']; exact hl'.1)
      have b3 := card_sdiff_nbrIn_le hD u₁ l (by rw [hu₁]; exact hl'.2)
      have b4 := card_sdiff_nbrIn_le hD u₂ l (by rw [hu₂]; exact hl'.2)
      have e2 : (#{z ∈ B | part z = l} : ℝ) ≤ #(P part l \ nbrIn G part v l) +
          #(P part l \ nbrIn G part v' l) + #(P part l \ nbrIn G part u₁ l) +
          #(P part l \ nbrIn G part u₂ l) := by
        exact_mod_cast (card_le_card hsub).trans e1
      linarith
    have hbad := card_cl_meet_le hD hδr' J B (by positivity) hBl
    have hsplit := card_filter_add_card_filter_not (s := cl G part J)
      (fun A => ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ G.Adj u₁ a ∧ G.Adj u₂ a)
    have heq : ({A ∈ cl G part J | ¬ ∀ a ∈ A, G.Adj v a ∧ G.Adj v' a ∧ G.Adj u₁ a ∧
        G.Adj u₂ a} : Finset (Finset V)) = {T ∈ cl G part J | ∃ z ∈ T, z ∈ B} := by
      ext T
      simp only [mem_filter, hB, mem_univ, true_and]
      push Not
      rfl
    rw [heq, ← hℋ] at hsplit
    have hJcard : (#J : ℝ) ≤ r := by
      have : #J ≤ r := (card_le_univ J).trans (by simp)
      exact_mod_cast this
    have hkJ0 : (0 : ℝ) ≤ k G part J := Nat.cast_nonneg _
    have hbad' : (#{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} : ℝ) ≤ 9 / 32 * k G part J := by
      refine hbad.trans ?_
      have : (#J : ℝ) * (4 * (1 / (16 * (r : ℝ))) * (1 + 2 * (1 / (16 * (r : ℝ))) * r)) ≤
          9 / 32 := by
        have e : (4 * (1 / (16 * (r : ℝ))) * (1 + 2 * (1 / (16 * (r : ℝ))) * r)) =
            9 / (32 * r) := by
          field_simp
          ring
        rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    have hkJ : (k G part univ : ℝ) ≤ n ^ 2 * k G part J := by
      have hjmem : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
      have l1 := k_le_mul_k_erase hD univ (mem_univ i)
      have l2 := k_le_mul_k_erase hD (univ.erase i) hjmem
      rw [← hJ] at l2
      nlinarith [mul_le_mul_of_nonneg_left l2 hn'.le]
    have hsplitR : (k G part J : ℝ) = #ℋ + #{T ∈ cl G part J | ∃ z ∈ T, z ∈ B} := by
      unfold k
      exact_mod_cast hsplit.symm
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hinv : (#ℋ : ℝ)⁻¹ ≤ 2 * n ^ 2 / k G part univ := by
    refine (inv_card_le (by positivity) hcard).trans (le_of_eq ?_)
    rw [one_div_div]
  -- the gadget
  refine ⟨(#ℋ : ℝ)⁻¹ • ∑ A ∈ ℋ, ψA A, ?_, fun p q => ?_, fun K _ => ?_⟩
  · rw [total_smul, total_sum, sum_eq_zero htotal, mul_zero]
  · have hℋpos : (0 : ℝ) < #ℋ := lt_of_lt_of_le (by positivity) hcard
    rw [load_smul, load_sum, sum_congr rfl fun A hA => hload A hA p q, sum_const, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hℋpos.ne', one_mul]
  · refine (abs_avg_le ψA K _ fun A hA => hbound A hA K).trans ?_
    have hsum : ∑ A ∈ ℋ, ind (A = K \ X ∧ #(K ∩ X) = 2) ≤ ind (#(K ∩ X) = 2) := by
      simp_rw [ind_and]
      rw [← sum_mul]
      exact mul_le_of_le_one_left (ind_nonneg _) (sum_ind_eq_le_one ℋ _)
    have hinv0 : (0 : ℝ) ≤ (#ℋ : ℝ)⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left hsum hinv0).trans ?_
    rw [← hX]
    by_cases hc : #(K ∩ X) = 2
    · rw [ind_pos hc, if_pos hc, mul_one]
      exact hinv
    · rw [ind_neg hc, if_neg hc, mul_zero]
end Montgomery
