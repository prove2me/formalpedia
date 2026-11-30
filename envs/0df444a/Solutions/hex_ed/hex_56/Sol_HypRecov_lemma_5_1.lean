-- Prove2me | solution 1 for HypRecov.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:41:47.049889+00:00
-- url     : https://prove2.me/submissions/00ae38e5-ab9c-4476-a793-2baa1872efb1

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_4d.hex_41.Def_HypRecov_twoSection
import Definitions.hex_ba.hex_f1.Def_HypRecov_Safe
import Definitions.hex_65.hex_cd.Def_HypRecov_envelope
import Definitions.hex_96.hex_5e.Def_HypRecov_heavyCore

open HypRecov

namespace HypRecov.FE

variable {n : ℕ}

lemma codeg_comm (J : Finset (Finset (Fin n))) (u v : Fin n) : codeg J u v = codeg J v u := by
  unfold codeg
  congr 1
  ext e
  simp [and_comm]

lemma avail_symm {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ} {u v : Fin n}
    (h : avail J P₀ M u v) : avail J P₀ M v u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [codeg_comm] at h3 h4
  exact ⟨Ne.symm h1, Ne.symm h2, h3, h4⟩

/-- Every residual edge containing a crossing pair `xy` is a boundary edge containing `x`. -/
lemma codeg_le_deg (J : Finset (Finset (Fin n))) (S : Finset (Fin n)) {x y : Fin n}
    (hxy : ¬ (x ∈ S ↔ y ∈ S)) :
    codeg J x y ≤ ((bdry J S).filter (fun e => x ∈ e)).card := by
  unfold codeg
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, bdry] at he ⊢
  refine ⟨⟨he.1, ?_, ?_⟩, he.2.1⟩
  · by_cases hx : x ∈ S
    · exact ⟨x, Finset.mem_inter.2 ⟨he.2.1, hx⟩⟩
    · exact ⟨y, Finset.mem_inter.2 ⟨he.2.2, by tauto⟩⟩
  · by_cases hx : x ∈ S
    · exact ⟨y, Finset.mem_sdiff.2 ⟨he.2.2, by tauto⟩⟩
    · exact ⟨x, Finset.mem_sdiff.2 ⟨he.2.1, hx⟩⟩

lemma codeg_pos {J : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ J) {x y : Fin n}
    (hx : x ∈ e) (hy : y ∈ e) : 1 ≤ codeg J x y := by
  unfold codeg
  exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hx, hy⟩⟩

lemma not_heavy {J : Finset (Finset (Fin n))} {S : Finset (Fin n)} {M : ℕ} {x : Fin n} :
    x ∉ heavyCore J S M ↔ ((bdry J S).filter (fun e => x ∈ e)).card < M := by
  simp [heavyCore]

lemma mem_heavy {J : Finset (Finset (Fin n))} {S : Finset (Fin n)} {M : ℕ} {x : Fin n} :
    x ∈ heavyCore J S M ↔ M ≤ ((bdry J S).filter (fun e => x ∈ e)).card := by
  simp [heavyCore]

/-- A light vertex `x` of a boundary edge and a member `y` on the other shore form an available
pair. -/
lemma avail_of_light {E J : Finset (Finset (Fin n))} {k : ℕ} {P₀ : Fin n → Fin n} {M : ℕ}
    (hP₀ : Safe E k P₀) {S : Finset (Fin n)} (hS : cut E S < k)
    {e : Finset (Fin n)} (he : e ∈ J) {x y : Fin n} (hx : x ∈ e) (hy : y ∈ e)
    (hxy : ¬ (x ∈ S ↔ y ∈ S)) (hxl : x ∉ heavyCore J S M) : avail J P₀ M x y := by
  refine ⟨?_, fun h => hxy (hP₀ S hS x y h), codeg_pos he hx hy, ?_⟩
  · rintro rfl; exact hxy Iff.rfl
  · exact lt_of_le_of_lt (codeg_le_deg J S hxy) (not_heavy.1 hxl)

lemma known_sub (J : Finset (Finset (Fin n))) (P₀ : Fin n → Fin n) (M : ℕ) (e : Finset (Fin n)) :
    knownMembers J P₀ M e ⊆ e := by
  intro x hx
  simp only [knownMembers, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.1

lemma mem_known {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ} {e : Finset (Fin n)}
    {x y : Fin n} (hx : x ∈ e) (hy : y ∈ e) (h : avail J P₀ M x y) :
    x ∈ knownMembers J P₀ M e := by
  simp only [knownMembers, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hx, y, hy, h⟩

/-- `P_e ⊆ e ⊆ U_e` for a residual edge. -/
lemma sub_envelope {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ}
    {e : Finset (Fin n)} (he : e ∈ J) : e ⊆ envelope J P₀ M e := by
  intro v hv
  simp only [envelope, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun p hp => ?_, ?_⟩
  · by_cases h : v = p
    · exact Or.inl h
    · exact Or.inr ⟨Ne.symm h, Or.inr (codeg_pos he (known_sub _ _ _ _ hp) hv)⟩
  · rintro ⟨p, hp, _, h⟩
    exact h ⟨known_sub _ _ _ _ hp, hv⟩

lemma opp_of_shore {S A : Finset (Fin n)} (hA : A = S ∨ A = Sᶜ) {x y : Fin n} (hx : x ∈ A)
    (hy : y ∉ A) : ¬ (x ∈ S ↔ y ∈ S) := by
  rcases hA with rfl | rfl
  · tauto
  · simp only [Finset.mem_compl] at hx hy; tauto

/-- Existence of a member on the opposite shore. -/
lemma exists_opp {J : Finset (Finset (Fin n))} {S e : Finset (Fin n)} (he : e ∈ bdry J S)
    (x : Fin n) : ∃ y ∈ e, ¬ (x ∈ S ↔ y ∈ S) := by
  simp only [bdry, Finset.mem_filter] at he
  obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := he
  rw [Finset.mem_inter] at ha
  rw [Finset.mem_sdiff] at hb
  by_cases hx : x ∈ S
  · exact ⟨b, hb.1, by tauto⟩
  · exact ⟨a, ha.1, by tauto⟩

/-- **Core of Lemma 5.1.** If the boundary edge `e` has a light vertex `x` on shore `A`, then
`U_e ∖ e ⊆ Z ∩ A`. -/
lemma envelope_sdiff_sub {E J : Finset (Finset (Fin n))} {k : ℕ} {P₀ : Fin n → Fin n} {M : ℕ}
    (hP₀ : Safe E k P₀) {S : Finset (Fin n)} (hS : cut E S < k) {e : Finset (Fin n)}
    (he : e ∈ bdry J S) {A : Finset (Fin n)} (hA : A = S ∨ A = Sᶜ) {x : Fin n} (hx : x ∈ e)
    (hxA : x ∈ A) (hxl : x ∉ heavyCore J S M) :
    envelope J P₀ M e \ e ⊆ heavyCore J S M ∩ A := by
  have heJ : e ∈ J := (Finset.mem_filter.1 he).1
  intro v hv
  rw [Finset.mem_sdiff] at hv
  obtain ⟨hvU, hve⟩ := hv
  simp only [envelope, Finset.mem_filter, Finset.mem_univ, true_and] at hvU
  obtain ⟨hU1, hU2⟩ := hvU
  -- any known member opposite `v` has codegree at least `M` with `v`
  have key : ∀ p ∈ knownMembers J P₀ M e, ¬ (p ∈ S ↔ v ∈ S) → M ≤ codeg J p v := by
    intro p hp hpv
    by_contra hlt
    push Not at hlt
    have hpe : p ∈ e := known_sub _ _ _ _ hp
    have hne : p ≠ v := by rintro rfl; exact hve hpe
    have hP : P₀ p ≠ P₀ v := fun h => hpv (hP₀ S hS p v h)
    have hc : 1 ≤ codeg J p v := by
      rcases hU1 p hp with h | ⟨_, h | h⟩
      · exact absurd h.symm hne
      · exact absurd h hP
      · exact h
    exact hU2 ⟨p, hp, ⟨hne, hP, hc, hlt⟩, fun h => hve h.2⟩
  obtain ⟨y, hy, hxy⟩ := exists_opp he x
  have hxP : x ∈ knownMembers J P₀ M e :=
    mem_known hx hy (avail_of_light hP₀ hS heJ hx hy hxy hxl)
  have hyP : y ∈ knownMembers J P₀ M e :=
    mem_known hy hx (avail_symm (avail_of_light hP₀ hS heJ hx hy hxy hxl))
  -- `v` lies on the shore of `x`
  have hvx : (x ∈ S ↔ v ∈ S) := by
    by_contra hxv
    have h1 := key x hxP hxv
    have h2 := codeg_le_deg J S hxv
    have h3 := not_heavy.1 hxl
    omega
  have hyv : ¬ (y ∈ S ↔ v ∈ S) := by tauto
  refine Finset.mem_inter.2 ⟨?_, ?_⟩
  · rw [mem_heavy]
    have h1 := key y hyP hyv
    rw [codeg_comm] at h1
    exact le_trans h1 (codeg_le_deg J S (by tauto))
  · rcases hA with rfl | rfl
    · exact hvx.1 hxA
    · rw [Finset.mem_compl] at hxA ⊢
      tauto

/-- If `e` has light vertices on both shores, its envelope is exact. -/
lemma envelope_eq_of_two_sides {E J : Finset (Finset (Fin n))} {k : ℕ} {P₀ : Fin n → Fin n}
    {M : ℕ} (hP₀ : Safe E k P₀) {S : Finset (Fin n)} (hS : cut E S < k) {e : Finset (Fin n)}
    (he : e ∈ bdry J S) {x y : Fin n} (hx : x ∈ e) (hxS : x ∈ S) (hxl : x ∉ heavyCore J S M)
    (hy : y ∈ e) (hyS : y ∉ S) (hyl : y ∉ heavyCore J S M) :
    envelope J P₀ M e = e := by
  have heJ : e ∈ J := (Finset.mem_filter.1 he).1
  refine Finset.Subset.antisymm ?_ (sub_envelope heJ)
  intro v hv
  by_contra hve
  have h1 := envelope_sdiff_sub hP₀ hS he (Or.inl rfl) hx hxS hxl
    (Finset.mem_sdiff.2 ⟨hv, hve⟩)
  have h2 := envelope_sdiff_sub hP₀ hS he (A := Sᶜ) (Or.inr rfl) hy
    (Finset.mem_compl.2 hyS) hyl (Finset.mem_sdiff.2 ⟨hv, hve⟩)
  rw [Finset.mem_inter] at h1 h2
  exact (Finset.mem_compl.1 h2.2) h1.2

lemma Mpow_pos (k : ℕ) : 0 < Mpow k := by
  unfold Mpow; positivity

lemma lt_two_Mpow (k : ℕ) : k - 1 < 2 * Mpow k := by
  unfold Mpow
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) k
  have h1 := Nat.one_le_two_pow (n := Nat.clog 2 k)
  have h2 := Nat.one_le_two_pow (n := Nat.clog 2 k - 1)
  rcases Nat.eq_zero_or_pos (Nat.clog 2 k) with h0 | h0
  · rw [h0] at h ⊢; simp at h ⊢; omega
  · have : 2 * 2 ^ (Nat.clog 2 k - 1) = 2 ^ Nat.clog 2 k := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- Degree sum: `∑_v d_F(v) = ∑_{e∈F} |e|`. -/
lemma sum_deg (F : Finset (Finset (Fin n))) :
    ∑ v, (F.filter (fun e => v ∈ e)).card = ∑ e ∈ F, e.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma heavy_card_mul_le (J : Finset (Finset (Fin n))) (S : Finset (Fin n)) (M r : ℕ)
    (hE : ∀ e ∈ J, e.card = r) :
    (heavyCore J S M).card * M ≤ r * (bdry J S).card := by
  have h1 : (heavyCore J S M).card * M ≤
      ∑ v ∈ heavyCore J S M, ((bdry J S).filter (fun e => v ∈ e)).card := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun v hv => mem_heavy.1 hv)
  have h2 : ∑ v ∈ heavyCore J S M, ((bdry J S).filter (fun e => v ∈ e)).card ≤
      ∑ v, ((bdry J S).filter (fun e => v ∈ e)).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h3 : ∑ e ∈ bdry J S, e.card = r * (bdry J S).card := by
    have hb : ∀ e ∈ bdry J S, e.card = r := fun e he => hE e (Finset.mem_filter.1 he).1
    rw [Finset.sum_const_nat hb, mul_comm]
  rw [sum_deg] at h2
  omega

lemma heavy_isClique (J : Finset (Finset (Fin n))) (S : Finset (Fin n)) (M : ℕ)
    (ht : (bdry J S).card < 2 * M) :
    (twoSection J).IsClique (heavyCore J S M : Set (Fin n)) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_heavy] at hu hv
  refine ⟨huv, ?_⟩
  set Fu := (bdry J S).filter (fun e => u ∈ e)
  set Fv := (bdry J S).filter (fun e => v ∈ e)
  have hU : (Fu ∪ Fv).card ≤ (bdry J S).card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have := Finset.card_union_add_card_inter Fu Fv
  obtain ⟨e, he⟩ : (Fu ∩ Fv).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_inter] at he
  simp only [Fu, Fv, Finset.mem_filter] at he
  exact ⟨e, (Finset.mem_filter.1 he.1.1).1, he.1.2, he.2.2⟩

/-- **Lemma 5.1, general form** (any residual `J ⊆ E`, any `k`, `1 ≤ r`). -/
theorem lemma_5_1_general {E J : Finset (Finset (Fin n))} (r k : ℕ) (hr : 1 ≤ r)
    (hE : ∀ e ∈ E, e.card = r) (hJ : J ⊆ E) (P₀ : Fin n → Fin n) (hP₀ : Safe E k P₀)
    (S : Finset (Fin n)) (hS : cut E S < k) :
    (bdry J S).card ≤ k - 1 ∧
    ((heavyCore J S (Mpow k)).card : ℝ) ≤ (r : ℝ) * (bdry J S).card / Mpow k ∧
    (r : ℝ) * (bdry J S).card / Mpow k < 2 * r ∧
    (twoSection J).IsClique (heavyCore J S (Mpow k) : Set (Fin n)) ∧
    (∀ e ∈ bdry J S, ∀ A : Finset (Fin n), (A = S ∨ A = Sᶜ) →
      ∀ x ∈ e, x ∉ heavyCore J S (Mpow k) → x ∈ A →
        (∃ u ∈ e, ∃ v ∈ e, avail J P₀ (Mpow k) u v) ∧
        x ∈ knownMembers J P₀ (Mpow k) e ∧
        (knownMembers J P₀ (Mpow k) e ∩ S).Nonempty ∧
        (knownMembers J P₀ (Mpow k) e \ S).Nonempty ∧
        envelope J P₀ (Mpow k) e \ e ⊆ heavyCore J S (Mpow k) ∩ A) ∧
    (∀ e ∈ bdry J S,
      (∃ x ∈ e, x ∈ S ∧ x ∉ heavyCore J S (Mpow k)) →
      (∃ x ∈ e, x ∉ S ∧ x ∉ heavyCore J S (Mpow k)) →
      envelope J P₀ (Mpow k) e = e) := by
  have hsub : bdry J S ⊆ bdry E S := by
    intro e he
    simp only [bdry, Finset.mem_filter] at he ⊢
    exact ⟨hJ he.1, he.2⟩
  have ht : (bdry J S).card ≤ k - 1 := by
    have := Finset.card_le_card hsub
    unfold cut at hS
    omega
  have hM := Mpow_pos k
  have h2M := lt_two_Mpow k
  have hMR : (0 : ℝ) < Mpow k := by exact_mod_cast hM
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hMR]
    have := heavy_card_mul_le J S (Mpow k) r (fun e he => hE e (hJ he))
    exact_mod_cast this
  · rw [div_lt_iff₀ hMR]
    have h1 : (bdry J S).card < 2 * Mpow k := by omega
    have h3 : r * (bdry J S).card < r * (2 * Mpow k) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have h4 : ((r * (bdry J S).card : ℕ) : ℝ) < ((r * (2 * Mpow k) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  · exact heavy_isClique J S (Mpow k) (by omega)
  · intro e he A hA x hx hxl hxA
    have heJ : e ∈ J := (Finset.mem_filter.1 he).1
    obtain ⟨y, hy, hxy⟩ := exists_opp he x
    have hav := avail_of_light hP₀ hS heJ hx hy hxy hxl
    have hxP : x ∈ knownMembers J P₀ (Mpow k) e := mem_known hx hy hav
    have hyP : y ∈ knownMembers J P₀ (Mpow k) e := mem_known hy hx (avail_symm hav)
    refine ⟨⟨x, hx, y, hy, hav⟩, hxP, ?_, ?_, envelope_sdiff_sub hP₀ hS he hA hx hxA hxl⟩
    · by_cases hxS : x ∈ S
      · exact ⟨x, Finset.mem_inter.2 ⟨hxP, hxS⟩⟩
      · exact ⟨y, Finset.mem_inter.2 ⟨hyP, by tauto⟩⟩
    · by_cases hxS : x ∈ S
      · exact ⟨y, Finset.mem_sdiff.2 ⟨hyP, by tauto⟩⟩
      · exact ⟨x, Finset.mem_sdiff.2 ⟨hxP, hxS⟩⟩
  · rintro e he ⟨x, hx, hxS, hxl⟩ ⟨y, hy, hyS, hyl⟩
    exact envelope_eq_of_two_sides hP₀ hS he hx hxS hxl hy hyS hyl

end HypRecov.FE

theorem solution {n : ℕ} (E D : Finset (Finset (Fin n))) (r k : ℕ) (hr : 2 ≤ r) (_hk : 3 ≤ k)
    (hE : ∀ e ∈ E, e.card = r) (_hD : D ⊆ E) (P₀ : Fin n → Fin n) (hP₀ : Safe E k P₀)
    (S : Finset (Fin n)) (hS : cut E S < k) :
    (bdry (E \ D) S).card ≤ k - 1 ∧
    ((heavyCore (E \ D) S (Mpow k)).card : ℝ) ≤ (r : ℝ) * (bdry (E \ D) S).card / Mpow k ∧
    (r : ℝ) * (bdry (E \ D) S).card / Mpow k < 2 * r ∧
    (twoSection (E \ D)).IsClique (heavyCore (E \ D) S (Mpow k) : Set (Fin n)) ∧
    (∀ e ∈ bdry (E \ D) S, ∀ A : Finset (Fin n), (A = S ∨ A = Sᶜ) →
      ∀ x ∈ e, x ∉ heavyCore (E \ D) S (Mpow k) → x ∈ A →
        (∃ u ∈ e, ∃ v ∈ e, avail (E \ D) P₀ (Mpow k) u v) ∧
        x ∈ knownMembers (E \ D) P₀ (Mpow k) e ∧
        (knownMembers (E \ D) P₀ (Mpow k) e ∩ S).Nonempty ∧
        (knownMembers (E \ D) P₀ (Mpow k) e \ S).Nonempty ∧
        envelope (E \ D) P₀ (Mpow k) e \ e ⊆ heavyCore (E \ D) S (Mpow k) ∩ A) ∧
    (∀ e ∈ bdry (E \ D) S,
      (∃ x ∈ e, x ∈ S ∧ x ∉ heavyCore (E \ D) S (Mpow k)) →
      (∃ x ∈ e, x ∉ S ∧ x ∉ heavyCore (E \ D) S (Mpow k)) →
      envelope (E \ D) P₀ (Mpow k) e = e) :=
  HypRecov.FE.lemma_5_1_general r k (by omega) hE Finset.sdiff_subset P₀ hP₀ S hS
