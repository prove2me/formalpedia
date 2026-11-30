-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:13:07.148398+00:00
-- url     : https://prove2.me/submissions/27cdb8d7-1ca5-40de-8378-86a1a2094bd1

import Mathlib
import Definitions.hex_03.hex_50.Def_MultiplierAssoc206_Resolution_Graph
namespace MultiplierAssoc206.Resolution.ExpanderAux
open MultiplierAssoc206.Resolution Finset
open Classical
variable {N : ℕ}
noncomputable def PA (S T : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
  univ.filter fun π => ∀ x ∈ S, π x ∈ T
lemma card_preimage_perm (π : Equiv.Perm (Fin N)) (T : Finset (Fin N)) :
    (univ.filter fun b => π b ∈ T).card = T.card := by
  have : (univ.filter fun b => π b ∈ T) = T.map π.symm.toEmbedding := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro h; exact ⟨π b, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [this, card_map]
lemma row_count (S T : Finset (Fin N)) (π : Equiv.Perm (Fin N)) (hπ : π ∈ PA S T) :
    (Sᶜ.filter fun b => π b ∈ T).card = T.card - S.card := by
  simp only [PA, mem_filter, mem_univ, true_and] at hπ
  have hsub : S ⊆ univ.filter fun b => π b ∈ T := by
    intro x hx; simp [hπ x hx]
  have : (Sᶜ.filter fun b => π b ∈ T) = (univ.filter fun b => π b ∈ T) \ S := by
    ext b; simp [and_comm]
  rw [this, card_sdiff_of_subset hsub, card_preimage_perm]
lemma col_count (S T : Finset (Fin N)) (a b : Fin N) (ha : a ∉ S) (hb : b ∉ S) :
    ((PA S T).filter fun π => π b ∈ T).card = (PA (insert a S) T).card := by
  have hfix : ∀ x ∈ S, Equiv.swap a b x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))
  apply Finset.card_nbij' (fun π => π * Equiv.swap a b) (fun π => π * Equiv.swap a b)
  · intro π hπ
    simp only [PA, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simpa [Equiv.Perm.mul_apply] using hπ.2
    · simpa [Equiv.Perm.mul_apply, hfix x hx] using hπ.1 x hx
  · intro π hπ
    simp only [PA, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    refine ⟨fun x hx => ?_, ?_⟩
    · simpa [Equiv.Perm.mul_apply, hfix x hx] using hπ x (mem_insert_of_mem hx)
    · simpa [Equiv.Perm.mul_apply] using hπ a (mem_insert_self a S)
  · intro π _; simp [mul_assoc]
  · intro π _; simp [mul_assoc]
lemma perm_step (S T : Finset (Fin N)) (a : Fin N) (ha : a ∉ S) :
    (PA (insert a S) T).card * (N - S.card) = (PA S T).card * (T.card - S.card) := by
  have h1 : ∑ π ∈ PA S T, (Sᶜ.filter fun b => π b ∈ T).card
      = (PA S T).card * (T.card - S.card) := by
    rw [Finset.sum_congr rfl (fun π hπ => row_count S T π hπ), sum_const, smul_eq_mul]
  have h2 : ∑ π ∈ PA S T, (Sᶜ.filter fun b => π b ∈ T).card
      = ∑ b ∈ Sᶜ, ((PA S T).filter fun π => π b ∈ T).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  have h3 : ∑ b ∈ Sᶜ, ((PA S T).filter fun π => π b ∈ T).card
      = (N - S.card) * (PA (insert a S) T).card := by
    rw [Finset.sum_congr rfl (fun b hb => col_count S T a b ha (by simpa using hb)), sum_const,
      smul_eq_mul, card_compl, Fintype.card_fin]
  rw [← h1, h2, h3, mul_comm]
lemma PA_empty (T : Finset (Fin N)) : (PA (∅ : Finset (Fin N)) T).card = N.factorial := by
  simp [PA, Fintype.card_perm]
lemma perm_bound (T : Finset (Fin N)) (hT : T.card ≤ N) (S : Finset (Fin N)) :
    (PA S T).card * N ^ S.card ≤ T.card ^ S.card * N.factorial := by
  induction S using Finset.induction_on with
  | empty => simp [PA_empty]
  | insert a S ha ih =>
    rw [card_insert_of_notMem ha]
    have hs : S.card < N := by
      have hsub : S ⊆ univ.erase a := fun x hx => mem_erase.2 ⟨fun h => ha (h ▸ hx), mem_univ _⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
      have := a.2
      omega
    have hstep := perm_step S T a ha
    set f := (PA S T).card
    set f' := (PA (insert a S) T).card
    set s := S.card
    set t := T.card
    have key : (t - s) * N ≤ t * (N - s) := by
      rcases le_or_gt s t with h | h
      · have hT' : (t : ℤ) ≤ N := by exact_mod_cast hT
        zify [h, hs.le]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h.le]; simp
    have hpos : 0 < N - s := by omega
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc f' * N ^ (s+1) * (N - s) = (f' * (N - s)) * N ^ s * N := by ring
      _ = f * (t - s) * N ^ s * N := by rw [hstep]
      _ = (f * N ^ s) * ((t - s) * N) := by ring
      _ ≤ (t ^ s * N.factorial) * (t * (N - s)) := Nat.mul_le_mul ih key
      _ = t ^ (s+1) * N.factorial * (N - s) := by ring
noncomputable def GG (σ : Fin 9 → Equiv.Perm (Fin N)) : Finset (Fin N × Fin N) :=
  univ.image fun p : Fin 9 × Fin N => (p.2, σ p.1 p.2)
lemma mem_GG {σ : Fin 9 → Equiv.Perm (Fin N)} {a v : Fin N} :
    (a, v) ∈ GG σ ↔ ∃ i, σ i a = v := by
  simp only [GG, mem_image, mem_univ, true_and, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨i, x, rfl, h⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨i, a, rfl, h⟩
noncomputable def cnt (σ : Fin 9 → Equiv.Perm (Fin N)) (S : Finset (Fin N)) (v : Fin N) : ℕ :=
  (S.filter fun u => (u, v) ∈ GG σ).card
noncomputable def nbr (σ : Fin 9 → Equiv.Perm (Fin N)) (S : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun v => 0 < cnt σ S v
noncomputable def bdry (σ : Fin 9 → Equiv.Perm (Fin N)) (S : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun v => cnt σ S v = 1
def Good (σ : Fin 9 → Equiv.Perm (Fin N)) : Prop :=
  ∀ S : Finset (Fin N), S.Nonempty → 1000 * S.card ≤ N → 6 * S.card < (nbr σ S).card
lemma row_le (σ : Fin 9 → Equiv.Perm (Fin N)) (u : Fin N) :
    (univ.filter fun v => (u, v) ∈ GG σ).card ≤ 9 := by
  have : (univ.filter fun v => (u, v) ∈ GG σ) = univ.image (fun i => σ i u) := by
    ext v; simp [mem_GG]
  rw [this]
  calc _ ≤ (univ : Finset (Fin 9)).card := card_image_le
    _ = 9 := by simp
lemma sum_cnt (σ : Fin 9 → Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    ∑ v, cnt σ S v ≤ 9 * S.card := by
  have : ∑ v, cnt σ S v = ∑ u ∈ S, (univ.filter fun v => (u, v) ∈ GG σ).card := by
    simp only [cnt, card_filter]
    exact Finset.sum_comm
  rw [this]
  calc _ ≤ ∑ u ∈ S, 9 := sum_le_sum (fun u _ => row_le σ u)
    _ = 9 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
lemma bdry_of_good {σ : Fin 9 → Equiv.Perm (Fin N)} (hσ : Good σ) (S : Finset (Fin N))
    (hS : S.Nonempty) (hSN : 1000 * S.card ≤ N) : 3 * S.card + 2 ≤ (bdry σ S).card := by
  have hn := hσ S hS hSN
  have h2 : 2 * (nbr σ S).card ≤ ∑ v, cnt σ S v + (bdry σ S).card := by
    simp only [nbr, bdry, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    split_ifs <;> omega
  have := sum_cnt σ S
  omega
noncomputable def BT (S T : Finset (Fin N)) : Finset (Fin 9 → Equiv.Perm (Fin N)) :=
  Fintype.piFinset fun _ => PA S T
lemma card_BT (S T : Finset (Fin N)) : (BT S T).card = (PA S T).card ^ 9 := by
  simp [BT]
lemma not_good_mem {σ : Fin 9 → Equiv.Perm (Fin N)} (hσ : ¬ Good σ) :
    σ ∈ (Icc 1 (N / 1000)).biUnion (fun s => (powersetCard s (univ : Finset (Fin N))).biUnion
      fun S => (powersetCard (6 * s) (univ : Finset (Fin N))).biUnion fun T => BT S T) := by
  simp only [Good, not_forall, not_lt] at hσ
  obtain ⟨S, hS, hSN, hle⟩ := hσ
  have hs1 : 1 ≤ S.card := card_pos.2 hS
  obtain ⟨T, hT1, -, hT3⟩ := exists_subsuperset_card_eq (subset_univ (nbr σ S)) hle
    (by rw [card_univ, Fintype.card_fin]; omega)
  simp only [mem_biUnion, mem_Icc, mem_powersetCard, subset_univ, true_and]
  refine ⟨S.card, ⟨hs1, (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)⟩, S, rfl, T, hT3, ?_⟩
  simp only [BT, Fintype.mem_piFinset, PA, mem_filter, mem_univ, true_and]
  intro i x hx
  apply hT1
  have : 0 < cnt σ S (σ i x) := card_pos.2 ⟨x, mem_filter.2 ⟨hx, mem_GG.2 ⟨i, rfl⟩⟩⟩
  simpa [nbr] using this
lemma term_le (N s : ℕ) (hs : 1 ≤ s) (hsN : 1000 * s ≤ N) :
    (N.choose s : ℝ) * (N.choose (6 * s)) * ((6 * s : ℝ) / N) ^ (9 * s) ≤ (1 / 2) ^ s := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hspos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hch : ∀ r : ℕ, 0 < r → (N.choose r : ℝ) ≤ ((N : ℝ) * Real.exp 1 / r) ^ r := by
    intro r hr
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    have h1 := Nat.choose_le_pow_div (α := ℝ) r N
    have h2 := Real.pow_div_factorial_le_exp _ (le_of_lt hrpos) r
    have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    have h3 : (1 : ℝ) / r.factorial ≤ Real.exp r / (r : ℝ) ^ r := by
      rw [div_le_div_iff₀ hf (by positivity)]
      rw [div_le_iff₀ hf] at h2; linarith
    calc (N.choose r : ℝ) ≤ (N : ℝ) ^ r / r.factorial := h1
      _ = (N : ℝ) ^ r * (1 / r.factorial) := by ring
      _ ≤ (N : ℝ) ^ r * (Real.exp r / (r : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((N : ℝ) * Real.exp 1 / r) ^ r := by
          rw [div_pow, mul_pow, Real.exp_one_pow]; ring
  have hA := hch s (by omega)
  have hB := hch (6 * s) (by omega)
  have hC : (0 : ℝ) ≤ ((6 * s : ℝ) / N) ^ (9 * s) := by positivity
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hratio : (s : ℝ) / N ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    have : (1000 * s : ℝ) ≤ N := by exact_mod_cast hsN
    linarith
  have hX : Real.exp 1 ^ 7 * 216 * ((s : ℝ) / N) ^ 2 ≤ 1 / 2 := by
    have h7 : Real.exp 1 ^ 7 ≤ 3 ^ 7 := pow_le_pow_left₀ he0.le he.le 7
    have hr2 : ((s : ℝ) / N) ^ 2 ≤ (1 / 1000) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2
    calc Real.exp 1 ^ 7 * 216 * ((s : ℝ) / N) ^ 2 ≤ 3 ^ 7 * 216 * (1 / 1000) ^ 2 := by
          gcongr
      _ ≤ 1 / 2 := by norm_num
  calc (N.choose s : ℝ) * (N.choose (6 * s)) * ((6 * s : ℝ) / N) ^ (9 * s)
      ≤ ((N : ℝ) * Real.exp 1 / s) ^ s * ((N : ℝ) * Real.exp 1 / ((6 * s : ℕ) : ℝ)) ^ (6 * s)
          * ((6 * s : ℝ) / N) ^ (9 * s) := by
        gcongr
    _ = (Real.exp 1 ^ 7 * 216 * ((s : ℝ) / N) ^ 2) ^ s := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        push_cast
        field_simp
        ring
    _ ≤ (1 / 2) ^ s := pow_le_pow_left₀ (by positivity) hX s
lemma geom_half (K : ℕ) : ∑ s ∈ Icc 1 K, (1 / 2 : ℝ) ^ s = 1 - (1 / 2) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
lemma exists_good (N : ℕ) : ∃ σ : Fin 9 → Equiv.Perm (Fin N), Good σ := by
  by_contra hcon
  push Not at hcon
  set Bad := (Icc 1 (N / 1000)).biUnion (fun s => (powersetCard s (univ : Finset (Fin N))).biUnion
      fun S => (powersetCard (6 * s) (univ : Finset (Fin N))).biUnion fun T => BT S T)
  have hsub : (univ : Finset (Fin 9 → Equiv.Perm (Fin N))) ⊆ Bad :=
    fun σ _ => not_good_mem (hcon σ)
  have hcard : (N.factorial ^ 9 : ℕ) ≤ ∑ s ∈ Icc 1 (N / 1000), ∑ S ∈ powersetCard s (univ : Finset (Fin N)),
      ∑ T ∈ powersetCard (6 * s) (univ : Finset (Fin N)), (PA S T).card ^ 9 := by
    have h0 := card_le_card hsub
    rw [card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin] at h0
    refine le_trans h0 (le_trans card_biUnion_le (sum_le_sum fun s _ => le_trans card_biUnion_le
      (sum_le_sum fun S _ => le_trans card_biUnion_le (sum_le_sum fun T _ => ?_))))
    rw [card_BT]
  have hF : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hreal : ((N.factorial ^ 9 : ℕ) : ℝ) ≤ ∑ s ∈ Icc 1 (N / 1000), (1 / 2 : ℝ) ^ s * (N.factorial : ℝ) ^ 9 := by
    have hc : ((N.factorial ^ 9 : ℕ) : ℝ) ≤ ∑ s ∈ Icc 1 (N / 1000), ∑ S ∈ powersetCard s (univ : Finset (Fin N)),
      ∑ T ∈ powersetCard (6 * s) (univ : Finset (Fin N)), ((PA S T).card : ℝ) ^ 9 := by
      exact_mod_cast hcard
    refine le_trans hc (sum_le_sum fun s hs => ?_)
    rw [mem_Icc] at hs
    have hsN : 1000 * s ≤ N := by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 1000)).1 hs.2; omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have inner : ∀ S ∈ powersetCard s (univ : Finset (Fin N)), ∀ T ∈ powersetCard (6 * s) (univ : Finset (Fin N)),
        ((PA S T).card : ℝ) ^ 9 ≤ ((6 * s : ℝ) / N) ^ (9 * s) * (N.factorial : ℝ) ^ 9 := by
      intro S hS T hT
      rw [mem_powersetCard] at hS hT
      have hb := perm_bound T (by omega) S
      rw [hS.2, hT.2] at hb
      have hb' : ((PA S T).card : ℝ) * (N : ℝ) ^ s ≤ ((6 * s : ℕ) : ℝ) ^ s * N.factorial := by
        exact_mod_cast hb
      have hb2 : ((PA S T).card : ℝ) ≤ ((6 * s : ℝ) / N) ^ s * N.factorial := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        push_cast at hb'; linarith
      calc ((PA S T).card : ℝ) ^ 9 ≤ (((6 * s : ℝ) / N) ^ s * N.factorial) ^ 9 :=
            pow_le_pow_left₀ (by positivity) hb2 9
        _ = ((6 * s : ℝ) / N) ^ (9 * s) * (N.factorial : ℝ) ^ 9 := by ring
    calc ∑ S ∈ powersetCard s (univ : Finset (Fin N)), ∑ T ∈ powersetCard (6 * s) (univ : Finset (Fin N)),
          ((PA S T).card : ℝ) ^ 9
        ≤ ∑ S ∈ powersetCard s (univ : Finset (Fin N)), ∑ T ∈ powersetCard (6 * s) (univ : Finset (Fin N)),
          ((6 * s : ℝ) / N) ^ (9 * s) * (N.factorial : ℝ) ^ 9 :=
          sum_le_sum fun S hS => sum_le_sum fun T hT => inner S hS T hT
      _ = (N.choose s : ℝ) * (N.choose (6 * s)) * ((6 * s : ℝ) / N) ^ (9 * s) * (N.factorial : ℝ) ^ 9 := by
          simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 / 2) ^ s * (N.factorial : ℝ) ^ 9 :=
          mul_le_mul_of_nonneg_right (term_le N s hs.1 hsN) (by positivity)
  rw [← sum_mul, geom_half] at hreal
  push_cast at hreal
  have : (0 : ℝ) < (1 / 2) ^ (N / 1000) * (N.factorial : ℝ) ^ 9 := by positivity
  nlinarith
lemma col_le (σ : Fin 9 → Equiv.Perm (Fin N)) (w : Fin N) :
    (univ.filter fun u => (u, w) ∈ GG σ).card ≤ 9 := by
  have : (univ.filter fun u => (u, w) ∈ GG σ) = univ.image (fun i => (σ i).symm w) := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_GG, mem_image]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; simp⟩
  rw [this]
  calc _ ≤ (univ : Finset (Fin 9)).card := card_image_le
    _ = 9 := by simp
section Final
variable {m : ℕ}
noncomputable def EE (σ : Fin 9 → Equiv.Perm (Fin (m + 1))) : Finset (Fin (m + 1) × Fin m) :=
  univ.filter fun p => (p.1, Fin.castSucc p.2) ∈ GG σ ∨ p.1 = Fin.castSucc p.2
lemma star_inl_le {U V : Type} [Fintype U] [Fintype V] (E : Finset (U × V)) (u : U)
    (T : Finset V) (h : ∀ p ∈ E, p.1 = u → p.2 ∈ T) : (star E (Sum.inl u)).card ≤ T.card := by
  apply Finset.card_le_card_of_injOn (fun e : Edge E => e.1.2)
  · intro e he
    have he' : Incident (Sum.inl u) e := (mem_filter.1 he).2
    exact h e.1 e.2 he'
  · intro e₁ he₁ e₂ he₂ hh
    have h1 : Incident (Sum.inl u) e₁ := (mem_filter.1 he₁).2
    have h2 : Incident (Sum.inl u) e₂ := (mem_filter.1 he₂).2
    simp only [Incident] at h1 h2
    apply Subtype.ext
    exact Prod.ext (h1.trans h2.symm) hh
lemma star_inr_le {U V : Type} [Fintype U] [Fintype V] (E : Finset (U × V)) (v : V)
    (T : Finset U) (h : ∀ p ∈ E, p.2 = v → p.1 ∈ T) : (star E (Sum.inr v)).card ≤ T.card := by
  apply Finset.card_le_card_of_injOn (fun e : Edge E => e.1.1)
  · intro e he
    have he' : Incident (Sum.inr v) e := (mem_filter.1 he).2
    exact h e.1 e.2 he'
  · intro e₁ he₁ e₂ he₂ hh
    have h1 : Incident (Sum.inr v) e₁ := (mem_filter.1 he₁).2
    have h2 : Incident (Sum.inr v) e₂ := (mem_filter.1 he₂).2
    simp only [Incident] at h1 h2
    apply Subtype.ext
    exact Prod.ext hh (h1.trans h2.symm)
lemma deg_U (σ : Fin 9 → Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1)) :
    (star (EE σ) (Sum.inl u)).card ≤ 10 := by
  set R := univ.filter fun v : Fin m => (u, Fin.castSucc v) ∈ GG σ
  set R' := univ.filter fun v : Fin m => u = Fin.castSucc v
  have hT : (star (EE σ) (Sum.inl u)).card ≤ (R ∪ R').card := by
    apply star_inl_le
    rintro ⟨a, v⟩ hp rfl
    simp only [EE, mem_filter, mem_univ, true_and] at hp
    simp only [mem_union, R, R', mem_filter, mem_univ, true_and]
    exact hp
  have hR : R.card ≤ 9 := by
    refine le_trans ?_ (row_le σ u)
    apply Finset.card_le_card_of_injOn Fin.castSucc
    · intro v hv; simp only [R, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact hv
    · intro a _ b _ h; exact Fin.castSucc_injective _ h
  have hR' : R'.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [R', mem_filter, mem_univ, true_and] at ha hb
    exact Fin.castSucc_injective _ (ha.symm.trans hb)
  calc _ ≤ (R ∪ R').card := hT
    _ ≤ R.card + R'.card := card_union_le _ _
    _ ≤ 10 := by omega
lemma deg_V (σ : Fin 9 → Equiv.Perm (Fin (m + 1))) (v : Fin m) :
    (star (EE σ) (Sum.inr v)).card ≤ 10 := by
  set R := univ.filter fun u => (u, Fin.castSucc v) ∈ GG σ
  have hT : (star (EE σ) (Sum.inr v)).card ≤ (insert (Fin.castSucc v) R).card := by
    apply star_inr_le
    rintro ⟨a, w⟩ hp rfl
    simp only [EE, mem_filter, mem_univ, true_and] at hp
    simp only [mem_insert, R, mem_filter, mem_univ, true_and]
    exact Or.symm hp
  have hR : R.card ≤ 9 := col_le σ _
  calc _ ≤ (insert (Fin.castSucc v) R).card := hT
    _ ≤ R.card + 1 := card_insert_le _ _
    _ ≤ 10 := by omega
lemma bdry_EE {σ : Fin 9 → Equiv.Perm (Fin (m + 1))} (hσ : Good σ) (S : Finset (Fin (m + 1)))
    (hS : S.Nonempty) (hSm : 1000 * S.card ≤ m) : S.card ≤ (boundary (EE σ) S).card := by
  have hB := bdry_of_good hσ S hS (by omega)
  set B := bdry σ S
  set D := univ.filter fun v : Fin m => Fin.castSucc v ∈ B ∧ Fin.castSucc v ∉ S
  have hD : D ⊆ boundary (EE σ) S := by
    intro v hv
    simp only [D, mem_filter, mem_univ, true_and] at hv
    simp only [boundary, mem_filter, mem_univ, true_and]
    have : (S.filter fun u => (u, v) ∈ EE σ) = S.filter fun u => (u, Fin.castSucc v) ∈ GG σ := by
      ext u
      simp only [mem_filter, EE, mem_univ, true_and]
      constructor
      · rintro ⟨hu, h | h⟩
        · exact ⟨hu, h⟩
        · exact absurd (h ▸ hu) hv.2
      · rintro ⟨hu, h⟩; exact ⟨hu, Or.inl h⟩
    have h2 : cnt σ S (Fin.castSucc v) = 1 := (mem_filter.1 hv.1).2
    have h3 : (S.filter fun u => (u, v) ∈ EE σ).card = 1 := by rw [this]; exact h2
    convert h3 using 2
    ext u; simp
  have hBsub : B ⊆ insert (Fin.last m) (S ∪ D.image Fin.castSucc) := by
    intro w hw
    rcases Fin.eq_castSucc_or_eq_last w with ⟨v, rfl⟩ | rfl
    · by_cases hv : Fin.castSucc v ∈ S
      · exact mem_insert_of_mem (mem_union_left _ hv)
      · refine mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨v, ?_, rfl⟩))
        simp only [D, mem_filter, mem_univ, true_and]; exact ⟨hw, hv⟩
    · exact mem_insert_self _ _
  have h1 : B.card ≤ 1 + S.card + D.card := by
    calc B.card ≤ (insert (Fin.last m) (S ∪ D.image Fin.castSucc)).card := card_le_card hBsub
      _ ≤ (S ∪ D.image Fin.castSucc).card + 1 := card_insert_le _ _
      _ ≤ S.card + (D.image Fin.castSucc).card + 1 := by
          have := card_union_le S (D.image Fin.castSucc); omega
      _ ≤ 1 + S.card + D.card := by have := card_image_le (s := D) (f := Fin.castSucc); omega
  have h2 := card_le_card hD
  omega
end Final
theorem main_5_4 : ∃ (Δ : ℕ) (Γ ε : ℝ), 1 ≤ Γ ∧ 0 < ε ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ E : Finset (Fin (m + 1) × Fin m),
        MaxDegLE E Δ ∧ IsBoundaryExpander E (ε * m) Γ ∧ HasMatchingCoveringV E := by
  refine ⟨10, 1, 1 / 1000, le_refl _, by norm_num, 0, fun m _ => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_good (m + 1)
  refine ⟨EE σ, ?_, ?_, ?_⟩
  · intro w
    rcases w with u | v
    · exact deg_U σ u
    · exact deg_V σ v
  · intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hSm : 1000 * S.card ≤ m := by
        have : (1000 * S.card : ℝ) ≤ m := by linarith
        exact_mod_cast this
      have := bdry_EE hσ S hne hSm
      rw [one_mul]; exact_mod_cast this
  · refine ⟨univ.image (fun v : Fin m => (Fin.castSucc v, v)), ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      simp only [mem_image, mem_univ, true_and] at hp
      obtain ⟨v, rfl⟩ := hp
      simp [EE]
    · intro e he e' he' h
      simp only [mem_image, mem_univ, true_and] at he he'
      obtain ⟨v, rfl⟩ := he
      obtain ⟨v', rfl⟩ := he'
      rcases h with h | h
      · have := Fin.castSucc_injective _ h; subst this; rfl
      · simp only at h; subst h; rfl
    · intro v; exact ⟨(Fin.castSucc v, v), mem_image.2 ⟨v, mem_univ _, rfl⟩, rfl⟩
end MultiplierAssoc206.Resolution.ExpanderAux
open MultiplierAssoc206.Resolution in
theorem solution :
    ∃ (Δ : ℕ) (Γ ε : ℝ), 1 ≤ Γ ∧ 0 < ε ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ E : Finset (Fin (m + 1) × Fin m),
        MaxDegLE E Δ ∧ IsBoundaryExpander E (ε * m) Γ ∧ HasMatchingCoveringV E :=
  MultiplierAssoc206.Resolution.ExpanderAux.main_5_4
