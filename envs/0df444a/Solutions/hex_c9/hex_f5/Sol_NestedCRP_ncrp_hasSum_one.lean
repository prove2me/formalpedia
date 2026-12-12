-- Prove2me | solution 1 for NestedCRP.ncrp_hasSum_one
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-12T16:55:44.484609+00:00
-- url     : https://prove2.me/submissions/210f30d6-1c2c-467f-a104-4d980789b2f4

import Mathlib
import Definitions.hex_0b.hex_d2.Def_NestedCRP_ncrpMass

open NestedCRP

namespace NestedCRPSolM2

open Classical

lemma hasSum_sigma_of_nonneg {α : Type*} {β : α → Type*} {f : (Σ a, β a) → ℝ}
    {g : α → ℝ} {s : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hg : HasSum g s)
    (hfib : ∀ a, HasSum (fun b => f ⟨a, b⟩) (g a)) :
    HasSum f s := by
  have hnn : ∀ a, 0 ≤ g a := fun a => (hfib a).nonneg fun b => hf ⟨a, b⟩
  have hsum : Summable f := by
    apply summable_of_sum_le (c := s) hf
    intro F
    have h1 : ∑ p ∈ F, f p = ∑ a ∈ F.image Sigma.fst, ∑ p ∈ F with p.1 = a, f p :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem _ hp) f).symm
    rw [h1]
    calc ∑ a ∈ F.image Sigma.fst, ∑ p ∈ F with p.1 = a, f p
        ≤ ∑ a ∈ F.image Sigma.fst, g a := by
          apply Finset.sum_le_sum
          intro a _
          let Fa := F.filter (fun p => p.1 = a)
          let φ : {p // p ∈ Fa} → β a := fun p =>
            Eq.rec (motive := fun x _ => β x) p.1.2 (Finset.mem_filter.mp p.2).2
          have hφ_inj : Set.InjOn φ (Fa.attach : Set {p // p ∈ Fa}) := by
            intro ⟨⟨a₁, b₁⟩, h₁⟩ _ ⟨⟨a₂, b₂⟩, h₂⟩ _ heq
            have ha1 : a₁ = a := (Finset.mem_filter.mp h₁).2
            have ha2 : a₂ = a := (Finset.mem_filter.mp h₂).2
            subst ha1; subst ha2
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))
          have hsum_eq : ∑ b ∈ Fa.attach.image φ, f ⟨a, b⟩ = ∑ p ∈ Fa, f p := by
            rw [Finset.sum_image hφ_inj, ← Finset.sum_attach Fa f]
            apply Finset.sum_congr rfl
            rintro ⟨⟨a', b'⟩, hp⟩ _
            have ha' : a' = a := (Finset.mem_filter.mp hp).2
            subst ha'; rfl
          rw [← hsum_eq]
          exact sum_le_hasSum (Fa.attach.image φ) (fun b _ => hf ⟨a, b⟩) (hfib a)
      _ ≤ s := sum_le_hasSum (F.image Sigma.fst) (fun a _ => hnn a) hg
  exact HasSum.sigma_of_hasSum hg hfib hsum

lemma part_eq_bot_of_sepLevel_le {D : ℕ} (T : NestedCRP.Tree D) {ℓ : ℕ} (h : T.sepLevel ≤ ℓ) :
    T.part ℓ = ⊥ :=
  le_bot_iff.mp ((T.antitone h).trans (Nat.find_spec T.separated).le)

lemma rel_iff_eq_of_sepLevel_le {D : ℕ} (T : NestedCRP.Tree D) {ℓ : ℕ} (h : T.sepLevel ≤ ℓ)
    (a b : Fin D) : T.Rel ℓ a b ↔ a = b := by
  change (T.part ℓ).r a b ↔ a = b
  rw [part_eq_bot_of_sepLevel_le T h]
  rfl

lemma seat_pos {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) (d : Fin D) (ℓ : ℕ)
    (A : Finset (Fin D)) : 0 < seat γ T d ℓ A := by
  unfold seat
  apply div_pos
  · split_ifs with h
    · exact Nat.cast_pos.mpr h
    · exact hγ
  · positivity

lemma seat_eq_one_of_alone {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) (d : Fin D) (ℓ : ℕ)
    (A : Finset (Fin D)) (h : ∀ e ∈ A, ¬ T.Rel ℓ e d) :
    seat γ T d ℓ A = 1 := by
  have h1 : A.filter (fun e => T.Rel ℓ e d) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact h e
  have h2 : A.filter (fun e => T.Rel (ℓ + 1) e d) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro he hrel
    exact h e he (T.antitone (Nat.le_succ ℓ) hrel)
  unfold seat
  simp [h1, h2, hγ.ne']

lemma seat_eq_one_of_sepLevel_le {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) (d : Fin D)
    {ℓ : ℕ} (hℓ : T.sepLevel ≤ ℓ) {A : Finset (Fin D)} (hd : d ∉ A) :
    seat γ T d ℓ A = 1 := by
  apply seat_eq_one_of_alone hγ
  intro e he hrel
  rw [rel_iff_eq_of_sepLevel_le T hℓ] at hrel
  exact hd (hrel ▸ he)

lemma seat_congr_part {D : ℕ} (γ : ℝ) {T₁ T₂ : NestedCRP.Tree D} (d : Fin D) (ℓ : ℕ)
    (A : Finset (Fin D)) (h0 : T₁.part ℓ = T₂.part ℓ) (h1 : T₁.part (ℓ + 1) = T₂.part (ℓ + 1)) :
    seat γ T₁ d ℓ A = seat γ T₂ d ℓ A := by
  unfold seat Tree.Rel
  rw [h0, h1]

abbrev Cont {D : ℕ} (T₀ T' : NestedCRP.Tree D) (d : Fin D) (L : ℕ) :=
  {T'' : NestedCRP.Tree D // T₀.AgreesOff d T'' ∧ ∀ ℓ ≤ L, T''.part ℓ = T'.part ℓ}

lemma sigma_cont_ext {D : ℕ} {α : Type*} {f₀ f₁ : α → NestedCRP.Tree D} {d : Fin D} {L : ℕ}
    {x y : Σ a : α, Cont (f₀ a) (f₁ a) d L}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨a, ⟨Tx, hx1, hx2⟩⟩
  rcases y with ⟨b, ⟨Ty, hy1, hy2⟩⟩
  dsimp at h1 h2
  subst h1; subst h2; rfl

noncomputable def tailMass {D : ℕ} (γ : ℝ) (T : NestedCRP.Tree D) (d : Fin D) (L : ℕ) : ℝ :=
  ∏ ℓ ∈ Finset.Ico L (max L T.sepLevel), seat γ T d ℓ (Finset.univ.erase d)

lemma tailMass_nonneg {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) (d : Fin D) (L : ℕ) :
    0 ≤ tailMass γ T d L :=
  Finset.prod_nonneg fun ℓ _ => (seat_pos hγ T d ℓ _).le

lemma lastMass_eq_prod_mul_tailMass {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) (d : Fin D)
    (L : ℕ) :
    lastMass γ T d =
      (∏ ℓ ∈ Finset.range L, seat γ T d ℓ (Finset.univ.erase d)) * tailMass γ T d L := by
  unfold lastMass tailMass
  have h1 : ∏ ℓ ∈ Finset.range T.sepLevel, seat γ T d ℓ (Finset.univ.erase d) =
      ∏ ℓ ∈ Finset.range (max L T.sepLevel), seat γ T d ℓ (Finset.univ.erase d) := by
    rw [← Finset.prod_range_mul_prod_Ico _ (le_max_right L T.sepLevel)]
    have hone : ∏ ℓ ∈ Finset.Ico T.sepLevel (max L T.sepLevel),
        seat γ T d ℓ (Finset.univ.erase d) = 1 := by
      apply Finset.prod_eq_one
      intro ℓ hℓ
      exact seat_eq_one_of_sepLevel_le hγ T d (Finset.mem_Ico.mp hℓ).1 (Finset.notMem_erase d _)
    rw [hone, mul_one]
  rw [h1, ← Finset.prod_range_mul_prod_Ico _ (le_max_left L T.sepLevel)]

lemma tailMass_zero {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) (d : Fin D) :
    tailMass γ T d 0 = lastMass γ T d := by
  have h := lastMass_eq_prod_mul_tailMass hγ T d 0
  simpa using h.symm

lemma tailMass_eq_seat_mul_tailMass_succ {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D)
    (d : Fin D) (L : ℕ) :
    tailMass γ T d L = seat γ T d L (Finset.univ.erase d) * tailMass γ T d (L + 1) := by
  have hL := lastMass_eq_prod_mul_tailMass hγ T d L
  have hL1 := lastMass_eq_prod_mul_tailMass hγ T d (L + 1)
  rw [Finset.prod_range_succ, mul_assoc] at hL1
  have hpos : 0 < ∏ ℓ ∈ Finset.range L, seat γ T d ℓ (Finset.univ.erase d) :=
    Finset.prod_pos fun ℓ _ => seat_pos hγ T d ℓ _
  exact mul_left_cancel₀ hpos.ne' (hL.symm.trans hL1)

def pairSetoid {D : ℕ} (d e₀ : Fin D) : Setoid (Fin D) where
  r a b := a = b ∨ (a = d ∧ b = e₀) ∨ (a = e₀ ∧ b = d)
  iseqv :=
    { refl := fun a => Or.inl rfl
      symm := by rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      trans := by
        rintro a b c (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          simp_all }

lemma pairSetoid_ne_bot {D : ℕ} {d e₀ : Fin D} (h : e₀ ≠ d) :
    pairSetoid d e₀ ≠ ⊥ := by
  intro heq
  have hr : (pairSetoid d e₀).r e₀ d := Or.inr (Or.inr ⟨rfl, rfl⟩)
  rw [heq] at hr
  exact h hr

lemma setoid_eq_pairSetoid_of_le_of_ne_bot {D : ℕ} {d e₀ : Fin D} {s : Setoid (Fin D)}
    (hle : s ≤ pairSetoid d e₀) (hne : s ≠ ⊥) : s = pairSetoid d e₀ := by
  have hex : ∃ a b, a ≠ b ∧ s.r a b := by
    by_contra hall
    push Not at hall
    apply hne
    apply le_bot_iff.mp
    intro a b hab
    by_contra hneab
    exact hall a b hneab hab
  obtain ⟨a, b, hab, hsab⟩ := hex
  have hpair := hle hsab
  have hde : s.r d e₀ := by
    rcases hpair with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hab
    · exact hsab
    · exact s.symm hsab
  apply le_antisymm hle
  rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact s.refl x
  · exact hde
  · exact s.symm hde

def mkPairTree {D : ℕ} (T' : NestedCRP.Tree D) (d e₀ : Fin D) (L j : ℕ)
    (hpartL : T'.part L = pairSetoid d e₀) : NestedCRP.Tree D where
  part ℓ := if ℓ ≤ L then T'.part ℓ else if ℓ ≤ L + j then pairSetoid d e₀ else ⊥
  root := by simp [T'.root]
  antitone := by
    intro a b hab
    by_cases ha : a ≤ L
    · by_cases hb : b ≤ L
      · simp only [ha, hb, ↓reduceIte]; exact T'.antitone hab
      · by_cases hb2 : b ≤ L + j
        · simp only [ha, hb, hb2, ↓reduceIte]
          rw [← hpartL]; exact T'.antitone ha
        · simp only [ha, hb, hb2, ↓reduceIte]; exact bot_le
    · by_cases ha2 : a ≤ L + j
      · have hb : ¬ b ≤ L := by omega
        by_cases hb2 : b ≤ L + j
        · simp only [ha, ha2, hb, hb2, ↓reduceIte]; exact le_rfl
        · simp only [ha, ha2, hb, hb2, ↓reduceIte]; exact bot_le
      · have hb : ¬ b ≤ L := by omega
        have hb2 : ¬ b ≤ L + j := by omega
        simp only [ha, ha2, hb, hb2, ↓reduceIte]; exact le_rfl
  separated := ⟨L + j + 1, by
    have h1 : ¬ L + j + 1 ≤ L := by omega
    have h2 : ¬ L + j + 1 ≤ L + j := by omega
    simp [h1, h2]⟩

lemma mkPairTree_part_of_le {D : ℕ} (T' : NestedCRP.Tree D) (d e₀ : Fin D) (L j : ℕ)
    (hpartL : T'.part L = pairSetoid d e₀) {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    (mkPairTree T' d e₀ L j hpartL).part ℓ = T'.part ℓ := by
  simp [mkPairTree, hℓ]

lemma mkPairTree_part_mid {D : ℕ} (T' : NestedCRP.Tree D) (d e₀ : Fin D) (L j : ℕ)
    (hpartL : T'.part L = pairSetoid d e₀) {ℓ : ℕ} (h1 : L ≤ ℓ) (h2 : ℓ ≤ L + j) :
    (mkPairTree T' d e₀ L j hpartL).part ℓ = pairSetoid d e₀ := by
  by_cases h : ℓ ≤ L
  · have hEq : ℓ = L := le_antisymm h h1
    subst hEq; simp [mkPairTree, hpartL]
  · simp [mkPairTree, h, h2]

lemma mkPairTree_part_gt {D : ℕ} (T' : NestedCRP.Tree D) (d e₀ : Fin D) (L j : ℕ)
    (hpartL : T'.part L = pairSetoid d e₀) {ℓ : ℕ} (h : L + j < ℓ) :
    (mkPairTree T' d e₀ L j hpartL).part ℓ = ⊥ := by
  have h1 : ¬ ℓ ≤ L := by omega
  have h2 : ¬ ℓ ≤ L + j := by omega
  simp [mkPairTree, h1, h2]

lemma mkPairTree_sepLevel {D : ℕ} (T' : NestedCRP.Tree D) (d e₀ : Fin D) (L j : ℕ)
    (hpartL : T'.part L = pairSetoid d e₀) (hne : e₀ ≠ d) :
    (mkPairTree T' d e₀ L j hpartL).sepLevel = L + j + 1 := by
  unfold Tree.sepLevel
  rw [Nat.find_eq_iff]
  refine ⟨mkPairTree_part_gt T' d e₀ L j hpartL (by omega), ?_⟩
  intro m hm hbot
  by_cases hml : L ≤ m
  · rw [mkPairTree_part_mid T' d e₀ L j hpartL hml (by omega)] at hbot
    exact pairSetoid_ne_bot hne hbot
  · have hle : (mkPairTree T' d e₀ L j hpartL).part L ≤ (mkPairTree T' d e₀ L j hpartL).part m :=
      (mkPairTree T' d e₀ L j hpartL).antitone (by omega)
    rw [hbot, mkPairTree_part_of_le T' d e₀ L j hpartL le_rfl, hpartL] at hle
    exact pairSetoid_ne_bot hne (le_bot_iff.mp hle)

lemma mkPairTree_agreesOff {D : ℕ} (T₀ T' : NestedCRP.Tree D) (d e₀ : Fin D) (L j : ℕ)
    (hT' : T₀.AgreesOff d T') (hM : T₀.sepLevel ≤ L)
    (hpartL : T'.part L = pairSetoid d e₀) :
    T₀.AgreesOff d (mkPairTree T' d e₀ L j hpartL) := by
  intro ℓ a b ha hb
  by_cases hℓ : ℓ ≤ L
  · change T₀.Rel ℓ a b ↔ ((mkPairTree T' d e₀ L j hpartL).part ℓ).r a b
    rw [mkPairTree_part_of_le T' d e₀ L j hpartL hℓ]
    exact hT' ℓ a b ha hb
  · have h0 : T₀.Rel ℓ a b ↔ a = b := rel_iff_eq_of_sepLevel_le T₀ (by omega) a b
    rw [h0]
    by_cases hℓ2 : ℓ ≤ L + j
    · change a = b ↔ ((mkPairTree T' d e₀ L j hpartL).part ℓ).r a b
      rw [mkPairTree_part_mid T' d e₀ L j hpartL (by omega) hℓ2]
      change a = b ↔ a = b ∨ (a = d ∧ b = e₀) ∨ (a = e₀ ∧ b = d)
      simp [ha, hb]
    · change a = b ↔ ((mkPairTree T' d e₀ L j hpartL).part ℓ).r a b
      rw [mkPairTree_part_gt T' d e₀ L j hpartL (by omega)]
      rfl

lemma mkPairTree_tailMass {D : ℕ} {γ : ℝ} (T' : NestedCRP.Tree D) (d e₀ : Fin D)
    (L j : ℕ) (hpartL : T'.part L = pairSetoid d e₀) (hne : e₀ ≠ d) :
    tailMass γ (mkPairTree T' d e₀ L j hpartL) d L =
      (1 / (γ + 1)) ^ j * (γ / (γ + 1)) := by
  unfold tailMass
  have hsep := mkPairTree_sepLevel T' d e₀ L j hpartL hne
  rw [hsep, Nat.max_eq_right (by omega : L ≤ L + j + 1)]
  rw [Finset.prod_Ico_succ_top (by omega : L ≤ L + j)]
  have hf_pair : (Finset.univ.erase d).filter (fun e => (pairSetoid d e₀).r e d) = {e₀} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    constructor
    · rintro ⟨hed, h | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact absurd h hed
      · exact absurd rfl hed
      · rfl
    · rintro rfl
      exact ⟨hne, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hmid : ∏ ℓ ∈ Finset.Ico L (L + j),
      seat γ (mkPairTree T' d e₀ L j hpartL) d ℓ (Finset.univ.erase d) = (1 / (γ + 1)) ^ j := by
    have hconst : ∀ ℓ ∈ Finset.Ico L (L + j),
        seat γ (mkPairTree T' d e₀ L j hpartL) d ℓ (Finset.univ.erase d) = 1 / (γ + 1) := by
      intro ℓ hℓ
      have hℓ1 : L ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have hℓ2 : ℓ < L + j := (Finset.mem_Ico.mp hℓ).2
      have hp0 := mkPairTree_part_mid T' d e₀ L j hpartL (ℓ := ℓ) hℓ1 (by omega)
      have hp1 := mkPairTree_part_mid T' d e₀ L j hpartL (ℓ := ℓ + 1) (by omega) (by omega)
      unfold seat Tree.Rel
      rw [hp0, hp1, hf_pair]
      simp
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hlast : seat γ (mkPairTree T' d e₀ L j hpartL) d (L + j) (Finset.univ.erase d) =
      γ / (γ + 1) := by
    have hp0 := mkPairTree_part_mid T' d e₀ L j hpartL (ℓ := L + j) (by omega) le_rfl
    have hp1 := mkPairTree_part_gt T' d e₀ L j hpartL (ℓ := L + j + 1) (by omega)
    have hf1 : (Finset.univ.erase d).filter (fun e => (⊥ : Setoid (Fin D)).r e d) = ∅ := by
      ext e; simp
    unfold seat Tree.Rel
    rw [hp0, hp1, hf_pair, hf1]
    simp
  rw [hmid, hlast]

lemma hasSum_tailMass_base {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (d : Fin D) (T₀ : NestedCRP.Tree D)
    (L : ℕ) (T' : NestedCRP.Tree D) (hT' : T₀.AgreesOff d T') (hM : T₀.sepLevel ≤ L) :
    HasSum (fun T'' : Cont T₀ T' d L => tailMass γ T''.1 d L) 1 := by
  let A := (Finset.univ.erase d).filter fun e => T'.Rel L e d
  by_cases hA : A = ∅
  · have hbot : T'.part L = ⊥ := by
      apply le_bot_iff.mp
      intro a b hab
      by_cases had : a = d
      · rcases had with rfl
        by_cases hbd : b = a
        · exact hbd.symm
        · exfalso
          have hbA : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbd, Finset.mem_univ _⟩,
            (T'.part L).symm hab⟩
          rw [hA] at hbA; simp at hbA
      · by_cases hbd : b = d
        · rcases hbd with rfl
          exfalso
          have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨had, Finset.mem_univ _⟩,
            hab⟩
          rw [hA] at haA; simp at haA
        · exact (rel_iff_eq_of_sepLevel_le T₀ hM a b).mp ((hT' L a b had hbd).mpr hab)
    let _ : Unique (Cont T₀ T' d L) :=
      { default := ⟨T', hT', fun _ _ => rfl⟩
        uniq := fun ⟨T'', _, hpart⟩ => by
          apply Subtype.ext
          apply Tree.ext
          funext ℓ
          by_cases hℓ : ℓ ≤ L
          · exact hpart ℓ hℓ
          · have h1 : T''.part ℓ = ⊥ := le_bot_iff.mp
              ((T''.antitone (by omega : L ≤ ℓ)).trans (by rw [hpart L le_rfl, hbot]))
            have h2 : T'.part ℓ = ⊥ := le_bot_iff.mp
              ((T'.antitone (by omega : L ≤ ℓ)).trans hbot.le)
            rw [h1, h2] }
    have hsep : T'.sepLevel ≤ L := Nat.find_le hbot
    have hval : tailMass γ T' d L = 1 := by
      unfold tailMass
      rw [Nat.max_eq_left hsep, Finset.Ico_self, Finset.prod_empty]
    convert hasSum_unique (f := fun T'' : Cont T₀ T' d L => tailMass γ T''.1 d L)
    exact hval.symm
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    have he₀_ne : e₀ ≠ d := (Finset.mem_erase.mp (Finset.mem_filter.mp he₀).1).1
    have he₀_rel : T'.Rel L e₀ d := (Finset.mem_filter.mp he₀).2
    have hpartL : T'.part L = pairSetoid d e₀ := by
      apply Setoid.ext
      intro a b
      constructor
      · intro hab
        by_cases had : a = d
        · rcases had with rfl
          by_cases hbd : b = a
          · exact Or.inl hbd.symm
          · have hbe : T'.Rel L b e₀ :=
              (T'.part L).trans ((T'.part L).symm hab) ((T'.part L).symm he₀_rel)
            have hbe0 : T₀.Rel L b e₀ := (hT' L b e₀ hbd he₀_ne).mpr hbe
            have hbeq : b = e₀ := (rel_iff_eq_of_sepLevel_le T₀ hM b e₀).mp hbe0
            exact Or.inr (Or.inl ⟨rfl, hbeq⟩)
        · by_cases hbd : b = d
          · rcases hbd with rfl
            have hae : T'.Rel L a e₀ := (T'.part L).trans hab ((T'.part L).symm he₀_rel)
            have hae0 : T₀.Rel L a e₀ := (hT' L a e₀ had he₀_ne).mpr hae
            have haeq : a = e₀ := (rel_iff_eq_of_sepLevel_le T₀ hM a e₀).mp hae0
            exact Or.inr (Or.inr ⟨haeq, rfl⟩)
          · exact Or.inl ((rel_iff_eq_of_sepLevel_le T₀ hM a b).mp ((hT' L a b had hbd).mpr hab))
      · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact (T'.part L).refl a
        · exact (T'.part L).symm he₀_rel
        · exact he₀_rel
    let e : ℕ ≃ Cont T₀ T' d L :=
      { toFun := fun j =>
          ⟨mkPairTree T' d e₀ L j hpartL,
           mkPairTree_agreesOff T₀ T' d e₀ L j hT' hM hpartL,
           fun ℓ hℓ => mkPairTree_part_of_le T' d e₀ L j hpartL hℓ⟩
        invFun := fun T'' => T''.1.sepLevel - (L + 1)
        left_inv := fun j => by
          dsimp
          rw [mkPairTree_sepLevel T' d e₀ L j hpartL he₀_ne]
          omega
        right_inv := fun ⟨T'', hAg, hEq⟩ => by
          apply Subtype.ext
          dsimp only
          have hLlt : L < T''.sepLevel := by
            by_contra hle
            push Not at hle
            have hbot : T''.part L = ⊥ := part_eq_bot_of_sepLevel_le T'' hle
            rw [hEq L le_rfl, hpartL] at hbot
            exact pairSetoid_ne_bot he₀_ne hbot
          apply Tree.ext
          funext ℓ
          by_cases hℓ : ℓ ≤ L
          · rw [mkPairTree_part_of_le T' d e₀ L _ hpartL hℓ, hEq ℓ hℓ]
          · by_cases hℓ2 : ℓ < T''.sepLevel
            · rw [mkPairTree_part_mid T' d e₀ L (T''.sepLevel - (L + 1)) hpartL (by omega) (by omega)]
              have hle : T''.part ℓ ≤ pairSetoid d e₀ := by
                rw [← hpartL, ← hEq L le_rfl]; exact T''.antitone (by omega)
              have hne : T''.part ℓ ≠ ⊥ := Nat.find_min T''.separated hℓ2
              exact (setoid_eq_pairSetoid_of_le_of_ne_bot hle hne).symm
            · push Not at hℓ2
              rw [mkPairTree_part_gt T' d e₀ L (T''.sepLevel - (L + 1)) hpartL (by omega),
                  part_eq_bot_of_sepLevel_le T'' hℓ2] }
    rw [← e.hasSum_iff]
    change HasSum (fun j : ℕ => tailMass γ (e j).1 d L) 1
    have hfn : (fun j : ℕ => tailMass γ (e j).1 d L) =
        fun j : ℕ => (1 / (γ + 1)) ^ j * (γ / (γ + 1)) := by
      funext j
      exact mkPairTree_tailMass T' d e₀ L j hpartL he₀_ne
    rw [hfn]
    have hlt : 1 / (γ + 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hnn : 0 ≤ 1 / (γ + 1) := by positivity
    have hgeom := (hasSum_geometric_of_lt_one hnn hlt).mul_right (γ / (γ + 1))
    have hsum1 : (1 - 1 / (γ + 1))⁻¹ * (γ / (γ + 1)) = 1 := by
      have h1 : γ + 1 ≠ 0 := by linarith
      have h2 : γ ≠ 0 := hγ.ne'
      have h3 : 1 - 1 / (γ + 1) = γ / (γ + 1) := by field_simp; ring
      rw [h3]
      exact inv_mul_cancel₀ (div_ne_zero h2 h1)
    rwa [hsum1] at hgeom

def stepSetoid {D : ℕ} (T₀ : NestedCRP.Tree D) (d : Fin D) (L : ℕ) (c : Option (Finset (Fin D)))
    (hc : ∀ B, c = some B →
      (∀ x ∈ B, x ≠ d) ∧ (∀ x ∈ B, ∀ y ∈ B, T₀.Rel (L + 1) x y) ∧
      (∀ x ∈ B, ∀ y, y ≠ d → T₀.Rel (L + 1) x y → y ∈ B)) :
    Setoid (Fin D) where
  r a b :=
    match c with
    | none => (a = d ∧ b = d) ∨ (a ≠ d ∧ b ≠ d ∧ T₀.Rel (L + 1) a b)
    | some B =>
        (a = d ∧ b = d) ∨ (a ≠ d ∧ b ≠ d ∧ T₀.Rel (L + 1) a b) ∨
        (a = d ∧ b ∈ B) ∨ (a ∈ B ∧ b = d)
  iseqv := by
    cases c with
    | none =>
      exact
        { refl := fun a => by
            by_cases h : a = d
            · exact Or.inl ⟨h, h⟩
            · exact Or.inr ⟨h, h, (T₀.part (L + 1)).refl a⟩
          symm := by
            rintro a b (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨hb, ha, (T₀.part (L + 1)).symm hab⟩
          trans := by
            rintro a b c (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩) (⟨h1, h2⟩ | ⟨hb', hc', hbc⟩)
            · exact Or.inl ⟨rfl, h2⟩
            · exact absurd rfl hb'
            · exact absurd h1 hb
            · exact Or.inr ⟨ha, hc', (T₀.part (L + 1)).trans hab hbc⟩ }
    | some B =>
      obtain ⟨hnd, hrel, hclosed⟩ := hc B rfl
      exact
        { refl := fun a => by
            by_cases h : a = d
            · exact Or.inl ⟨h, h⟩
            · exact Or.inr (Or.inl ⟨h, h, (T₀.part (L + 1)).refl a⟩)
          symm := by
            rintro a b (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨hb, ha, (T₀.part (L + 1)).symm hab⟩)
            · exact Or.inr (Or.inr (Or.inr ⟨hb, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩))
          trans := by
            rintro a b c
              (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩)
              (⟨h1, h2⟩ | ⟨hb', hc', hbc⟩ | ⟨h1, hc'⟩ | ⟨hb', h2⟩)
            · exact Or.inl ⟨rfl, h2⟩
            · exact absurd rfl hb'
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hc'⟩))
            · exact absurd rfl (hnd _ hb')
            · exact absurd h1 hb
            · exact Or.inr (Or.inl ⟨ha, hc', (T₀.part (L + 1)).trans hab hbc⟩)
            · exact absurd h1 hb
            · exact Or.inr (Or.inr (Or.inr ⟨hclosed b hb' a ha ((T₀.part (L + 1)).symm hab), h2⟩))
            · exact absurd h1 (hnd _ hb)
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hclosed b hb c hc' hbc⟩))
            · exact absurd h1 (hnd _ hb)
            · exact Or.inl ⟨rfl, h2⟩
            · exact Or.inr (Or.inr (Or.inr ⟨ha, h2⟩))
            · exact absurd rfl hb'
            · exact Or.inr (Or.inl ⟨hnd _ ha, hnd _ hc', hrel a ha c hc'⟩)
            · exact absurd rfl (hnd _ hb') }

def sepOtherSetoid {D : ℕ} (T₀ : NestedCRP.Tree D) (d : Fin D) (ℓ : ℕ) : Setoid (Fin D) where
  r a b := (a = d ∧ b = d) ∨ (a ≠ d ∧ b ≠ d ∧ T₀.Rel ℓ a b)
  iseqv :=
    { refl := fun a => by
        by_cases h : a = d
        · exact Or.inl ⟨h, h⟩
        · exact Or.inr ⟨h, h, (T₀.part ℓ).refl a⟩
      symm := by
        rintro a b (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hb, ha, (T₀.part ℓ).symm hab⟩
      trans := by
        rintro a b c (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩) (⟨h1, h2⟩ | ⟨hb', hc', hbc⟩)
        · exact Or.inl ⟨rfl, h2⟩
        · exact absurd rfl hb'
        · exact absurd h1 hb
        · exact Or.inr ⟨ha, hc', (T₀.part ℓ).trans hab hbc⟩ }

def mkStepTree {D : ℕ} (T₀ T' : NestedCRP.Tree D) (d : Fin D) (L : ℕ) (hT' : T₀.AgreesOff d T')
    (c : Option (Finset (Fin D)))
    (hc : ∀ B, c = some B →
      (∀ x ∈ B, x ≠ d) ∧ (∀ x ∈ B, ∀ y ∈ B, T₀.Rel (L + 1) x y) ∧
      (∀ x ∈ B, ∀ y, y ≠ d → T₀.Rel (L + 1) x y → y ∈ B) ∧
      (∀ x ∈ B, T'.Rel L x d)) : NestedCRP.Tree D where
  part ℓ :=
    if ℓ ≤ L then T'.part ℓ
    else if ℓ = L + 1 then
      stepSetoid T₀ d L c (fun B hB => let h := hc B hB; ⟨h.1, h.2.1, h.2.2.1⟩)
    else sepOtherSetoid T₀ d ℓ
  root := by simp [T'.root]
  antitone := by
    have hstep_le : stepSetoid T₀ d L c (fun B hB => let h := hc B hB; ⟨h.1, h.2.1, h.2.2.1⟩) ≤
        T'.part L := by
      intro a b hab
      cases c with
      | none =>
        rcases hab with ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩
        · exact (T'.part L).refl _
        · exact (hT' L a b ha hb).mp (T₀.antitone (Nat.le_succ L) hab)
      | some B =>
        have hB := hc B rfl
        rcases hab with ⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩
        · exact (T'.part L).refl _
        · exact (hT' L a b ha hb).mp (T₀.antitone (Nat.le_succ L) hab)
        · exact (T'.part L).symm (hB.2.2.2 b hb)
        · exact hB.2.2.2 a ha
    intro a b hab
    by_cases ha : a ≤ L
    · by_cases hb : b ≤ L
      · simp only [ha, hb, ↓reduceIte]; exact T'.antitone hab
      · by_cases hb1 : b = L + 1
        · simp only [ha, hb1, ↓reduceIte, Nat.not_succ_le_self]
          exact hstep_le.trans (T'.antitone ha)
        · simp only [ha, hb, hb1, ↓reduceIte]
          intro x y hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy, hrel⟩
          · exact (T'.part a).refl _
          · exact T'.antitone ha ((hT' L x y hx hy).mp (T₀.antitone (by omega) hrel))
    · by_cases ha1 : a = L + 1
      · have hb : ¬ b ≤ L := by omega
        by_cases hb1 : b = L + 1
        · simp only [ha1, hb1, Nat.not_succ_le_self, ↓reduceIte]; exact le_rfl
        · simp only [ha1, hb, hb1, Nat.not_succ_le_self, ↓reduceIte]
          intro x y hxy
          have hlb : L + 1 ≤ b := by omega
          cases c with
          | none =>
            change (x = d ∧ y = d) ∨ (x ≠ d ∧ y ≠ d ∧ T₀.Rel (L + 1) x y)
            rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy, hrel⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨hx, hy, T₀.antitone hlb hrel⟩
          | some B =>
            change (x = d ∧ y = d) ∨ (x ≠ d ∧ y ≠ d ∧ T₀.Rel (L + 1) x y) ∨
              (x = d ∧ y ∈ B) ∨ (x ∈ B ∧ y = d)
            rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy, hrel⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨hx, hy, T₀.antitone hlb hrel⟩)
      · have hb : ¬ b ≤ L := by omega
        have hb1 : b ≠ L + 1 := by omega
        simp only [ha, ha1, hb, hb1, ↓reduceIte]
        intro x y hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy, hrel⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hx, hy, T₀.antitone hab hrel⟩
  separated := by
    refine ⟨max (L + 2) T₀.sepLevel, le_bot_iff.mp fun a b hab => ?_⟩
    have h1 : ¬ max (L + 2) T₀.sepLevel ≤ L := by omega
    have h2 : max (L + 2) T₀.sepLevel ≠ L + 1 := by omega
    have hpart : (if max (L + 2) T₀.sepLevel ≤ L then T'.part (max (L + 2) T₀.sepLevel)
        else if max (L + 2) T₀.sepLevel = L + 1 then
          stepSetoid T₀ d L c (fun B hB => let h := hc B hB; ⟨h.1, h.2.1, h.2.2.1⟩)
        else sepOtherSetoid T₀ d (max (L + 2) T₀.sepLevel)) =
        sepOtherSetoid T₀ d (max (L + 2) T₀.sepLevel) := by
      rw [if_neg h1, if_neg h2]
    rw [hpart] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨_, _, hrel⟩
    · rfl
    · exact (rel_iff_eq_of_sepLevel_le T₀ (le_max_right _ _) a b).mp hrel

lemma mkStepTree_part_le {D : ℕ} (T₀ T' : NestedCRP.Tree D) (d : Fin D) (L : ℕ)
    (hT' : T₀.AgreesOff d T') (c : Option (Finset (Fin D))) (hc) {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    (mkStepTree T₀ T' d L hT' c hc).part ℓ = T'.part ℓ := by
  simp [mkStepTree, hℓ]

lemma mkStepTree_part_succ {D : ℕ} (T₀ T' : NestedCRP.Tree D) (d : Fin D) (L : ℕ)
    (hT' : T₀.AgreesOff d T') (c : Option (Finset (Fin D))) (hc) :
    (mkStepTree T₀ T' d L hT' c hc).part (L + 1) =
      stepSetoid T₀ d L c (fun B hB => let h := hc B hB; ⟨h.1, h.2.1, h.2.2.1⟩) := by
  simp [mkStepTree]

lemma mkStepTree_part_gt {D : ℕ} (T₀ T' : NestedCRP.Tree D) (d : Fin D) (L : ℕ)
    (hT' : T₀.AgreesOff d T') (c : Option (Finset (Fin D))) (hc) {ℓ : ℕ}
    (h1 : ¬ ℓ ≤ L) (h2 : ℓ ≠ L + 1) :
    (mkStepTree T₀ T' d L hT' c hc).part ℓ = sepOtherSetoid T₀ d ℓ := by
  simp [mkStepTree, h1, h2]

lemma mkStepTree_agreesOff {D : ℕ} (T₀ T' : NestedCRP.Tree D) (d : Fin D) (L : ℕ)
    (hT' : T₀.AgreesOff d T') (c : Option (Finset (Fin D))) (hc) :
    T₀.AgreesOff d (mkStepTree T₀ T' d L hT' c hc) := by
  intro ℓ a b ha hb
  by_cases h1 : ℓ ≤ L
  · change T₀.Rel ℓ a b ↔ ((mkStepTree T₀ T' d L hT' c hc).part ℓ).r a b
    rw [mkStepTree_part_le T₀ T' d L hT' c hc h1]
    exact hT' ℓ a b ha hb
  · by_cases h2 : ℓ = L + 1
    · subst h2
      change T₀.Rel (L + 1) a b ↔ ((mkStepTree T₀ T' d L hT' c hc).part (L + 1)).r a b
      rw [mkStepTree_part_succ]
      cases c with
      | none =>
        change T₀.Rel (L + 1) a b ↔ (a = d ∧ b = d) ∨ (a ≠ d ∧ b ≠ d ∧ T₀.Rel (L + 1) a b)
        simp [ha, hb]
      | some B =>
        change T₀.Rel (L + 1) a b ↔
          (a = d ∧ b = d) ∨ (a ≠ d ∧ b ≠ d ∧ T₀.Rel (L + 1) a b) ∨
          (a = d ∧ b ∈ B) ∨ (a ∈ B ∧ b = d)
        simp [ha, hb]
    · change T₀.Rel ℓ a b ↔ ((mkStepTree T₀ T' d L hT' c hc).part ℓ).r a b
      rw [mkStepTree_part_gt T₀ T' d L hT' c hc h1 h2]
      change T₀.Rel ℓ a b ↔ (a = d ∧ b = d) ∨ (a ≠ d ∧ b ≠ d ∧ T₀.Rel ℓ a b)
      simp [ha, hb]

lemma hasSum_tailMass_aux {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (d : Fin D) (T₀ : NestedCRP.Tree D) :
    ∀ k L (T' : NestedCRP.Tree D), T₀.AgreesOff d T' → T₀.sepLevel ≤ L + k →
      HasSum (fun T'' : Cont T₀ T' d L => tailMass γ T''.1 d L) 1 := by
  intro k
  induction k with
  | zero =>
    intro L T' hT' hM
    exact hasSum_tailMass_base hγ d T₀ L T' hT' (by simpa using hM)
  | succ k ih =>
    intro L T' hT' hM
    let A : Finset (Fin D) := (Finset.univ.erase d).filter fun e => T'.Rel L e d
    let blk : Fin D → Finset (Fin D) :=
      fun e => (Finset.univ.erase d).filter fun e' => T₀.Rel (L + 1) e' e
    let blocks : Finset (Finset (Fin D)) := A.image blk
    have hblk_valid : ∀ B ∈ blocks,
        (∀ x ∈ B, x ≠ d) ∧ (∀ x ∈ B, ∀ y ∈ B, T₀.Rel (L + 1) x y) ∧
        (∀ x ∈ B, ∀ y, y ≠ d → T₀.Rel (L + 1) x y → y ∈ B) ∧
        (∀ x ∈ B, T'.Rel L x d) ∧ B.Nonempty := by
      intro B hB
      obtain ⟨e₀, he₀A, rfl⟩ := Finset.mem_image.mp hB
      have he₀_ne : e₀ ≠ d := (Finset.mem_erase.mp (Finset.mem_filter.mp he₀A).1).1
      have he₀_rel : T'.Rel L e₀ d := (Finset.mem_filter.mp he₀A).2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
      · intro x hx y hy
        exact (T₀.part (L + 1)).trans (Finset.mem_filter.mp hx).2
          ((T₀.part (L + 1)).symm (Finset.mem_filter.mp hy).2)
      · intro x hx y hy hxy
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩,
          (T₀.part (L + 1)).trans ((T₀.part (L + 1)).symm hxy) (Finset.mem_filter.mp hx).2⟩
      · intro x hx
        have hxne : x ≠ d := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
        have hx0 : T₀.Rel L x e₀ := T₀.antitone (Nat.le_succ L) (Finset.mem_filter.mp hx).2
        have hx' : T'.Rel L x e₀ := (hT' L x e₀ hxne he₀_ne).mp hx0
        exact (T'.part L).trans hx' he₀_rel
      · exact ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he₀_ne, Finset.mem_univ _⟩,
          (T₀.part (L + 1)).refl e₀⟩⟩
    let Choice := Option {B : Finset (Fin D) // B ∈ blocks}
    let mkTree : Choice → NestedCRP.Tree D := fun c =>
      match c with
      | none => mkStepTree T₀ T' d L hT' none (by intro _ h; cases h)
      | some ⟨B, hB⟩ => mkStepTree T₀ T' d L hT' (some B) (by
          intro B' hB'
          cases hB'
          have hv := hblk_valid B hB
          exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩)
    have hmk_agrees : ∀ c : Choice, T₀.AgreesOff d (mkTree c) := by
      intro c
      cases c with
      | none => exact mkStepTree_agreesOff T₀ T' d L hT' none _
      | some B => exact mkStepTree_agreesOff T₀ T' d L hT' (some B.1) _
    have hmk_le : ∀ (c : Choice) (ℓ : ℕ), ℓ ≤ L → (mkTree c).part ℓ = T'.part ℓ := by
      intro c ℓ hℓ
      cases c with
      | none => exact mkStepTree_part_le T₀ T' d L hT' none _ hℓ
      | some B => exact mkStepTree_part_le T₀ T' d L hT' (some B.1) _ hℓ
    have hmk_filter : ∀ c : Choice,
        (Finset.univ.erase d).filter (fun e => (mkTree c).Rel (L + 1) e d) =
          match c with
          | none => ∅
          | some B => B.1 := by
      intro c
      cases c with
      | none =>
        ext e
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.notMem_empty, iff_false, not_and]
        intro hed hrel
        change ((mkStepTree T₀ T' d L hT' none _).part (L + 1)).r e d at hrel
        rw [mkStepTree_part_succ] at hrel
        change (e = d ∧ d = d) ∨ (e ≠ d ∧ d ≠ d ∧ T₀.Rel (L + 1) e d) at hrel
        rcases hrel with ⟨h, _⟩ | ⟨_, h, _⟩
        · exact hed h
        · exact h rfl
      | some B =>
        ext e
        have hnd := (hblk_valid B.1 B.2).1
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hed, hrel⟩
          change ((mkStepTree T₀ T' d L hT' (some B.1) _).part (L + 1)).r e d at hrel
          rw [mkStepTree_part_succ] at hrel
          change (e = d ∧ d = d) ∨ (e ≠ d ∧ d ≠ d ∧ T₀.Rel (L + 1) e d) ∨
            (e = d ∧ d ∈ B.1) ∨ (e ∈ B.1 ∧ d = d) at hrel
          rcases hrel with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨heB, _⟩
          · exact absurd h hed
          · exact absurd rfl h
          · exact absurd h hed
          · exact heB
        · intro heB
          refine ⟨hnd e heB, ?_⟩
          change ((mkStepTree T₀ T' d L hT' (some B.1) _).part (L + 1)).r e d
          rw [mkStepTree_part_succ]
          exact Or.inr (Or.inr (Or.inr ⟨heB, rfl⟩))
    let toChoice : Cont T₀ T' d L → Choice := fun T'' =>
      let S := (Finset.univ.erase d).filter fun e => T''.1.Rel (L + 1) e d
      if hS : S.Nonempty then
        some ⟨S, by
          obtain ⟨e₀, he₀S⟩ := hS
          have he₀_ne : e₀ ≠ d := (Finset.mem_erase.mp (Finset.mem_filter.mp he₀S).1).1
          have he₀_rel1 : T''.1.Rel (L + 1) e₀ d := (Finset.mem_filter.mp he₀S).2
          have he₀_rel0 : T'.Rel L e₀ d := by
            have := T''.1.antitone (Nat.le_succ L) he₀_rel1
            change (T''.1.part L).r e₀ d at this
            rwa [T''.2.2 L le_rfl] at this
          have he₀A : e₀ ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he₀_ne, Finset.mem_univ _⟩, he₀_rel0⟩
          refine Finset.mem_image.mpr ⟨e₀, he₀A, ?_⟩
          ext e
          simp only [S, blk, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨hene, hrel0⟩
            refine ⟨hene, (T''.1.part (L + 1)).trans ((T''.2.1 (L + 1) e e₀ hene he₀_ne).mp hrel0) he₀_rel1⟩
          · rintro ⟨hene, hrel1⟩
            refine ⟨hene, (T''.2.1 (L + 1) e e₀ hene he₀_ne).mpr
              ((T''.1.part (L + 1)).trans hrel1 ((T''.1.part (L + 1)).symm he₀_rel1))⟩⟩
      else none
    have htoChoice_part : ∀ T'' : Cont T₀ T' d L,
        T''.1.part (L + 1) = (mkTree (toChoice T'')).part (L + 1) := by
      intro T''
      let S := (Finset.univ.erase d).filter fun e => T''.1.Rel (L + 1) e d
      by_cases hS : S.Nonempty
      · have htc : toChoice T'' = some ⟨S, _⟩ := dif_pos hS
        rw [htc]
        change T''.1.part (L + 1) = (mkStepTree T₀ T' d L hT' (some S) _).part (L + 1)
        rw [mkStepTree_part_succ]
        apply Setoid.ext
        intro a b
        change (T''.1.part (L + 1)).r a b ↔
          (a = d ∧ b = d) ∨ (a ≠ d ∧ b ≠ d ∧ T₀.Rel (L + 1) a b) ∨
          (a = d ∧ b ∈ S) ∨ (a ∈ S ∧ b = d)
        constructor
        · intro hab
          by_cases had : a = d
          · rcases had with rfl
            by_cases hbd : b = a
            · exact Or.inl ⟨rfl, hbd⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hbd, Finset.mem_univ _⟩, (T''.1.part (L + 1)).symm hab⟩⟩))
          · by_cases hbd : b = d
            · rcases hbd with rfl
              exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨had, Finset.mem_univ _⟩, hab⟩, rfl⟩))
            · exact Or.inr (Or.inl ⟨had, hbd, (T''.2.1 (L + 1) a b had hbd).mpr hab⟩)
        · rintro (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩)
          · exact (T''.1.part (L + 1)).refl _
          · exact (T''.2.1 (L + 1) a b ha hb).mp hab
          · exact (T''.1.part (L + 1)).symm (Finset.mem_filter.mp hb).2
          · exact (Finset.mem_filter.mp ha).2
      · have htc : toChoice T'' = none := dif_neg hS
        rw [htc]
        change T''.1.part (L + 1) = (mkStepTree T₀ T' d L hT' none _).part (L + 1)
        rw [mkStepTree_part_succ]
        rw [Finset.not_nonempty_iff_eq_empty] at hS
        apply Setoid.ext
        intro a b
        change (T''.1.part (L + 1)).r a b ↔
          (a = d ∧ b = d) ∨ (a ≠ d ∧ b ≠ d ∧ T₀.Rel (L + 1) a b)
        constructor
        · intro hab
          by_cases had : a = d
          · rcases had with rfl
            by_cases hbd : b = a
            · exact Or.inl ⟨rfl, hbd⟩
            · exfalso
              have hbS : b ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨hbd, Finset.mem_univ _⟩, (T''.1.part (L + 1)).symm hab⟩
              rw [hS] at hbS; simp at hbS
          · by_cases hbd : b = d
            · rcases hbd with rfl
              exfalso
              have haS : a ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_erase.mpr ⟨had, Finset.mem_univ _⟩, hab⟩
              rw [hS] at haS; simp at haS
            · exact Or.inr ⟨had, hbd, (T''.2.1 (L + 1) a b had hbd).mpr hab⟩
        · rintro (⟨rfl, rfl⟩ | ⟨ha, hb, hab⟩)
          · exact (T''.1.part (L + 1)).refl _
          · exact (T''.2.1 (L + 1) a b ha hb).mp hab
    let e : Cont T₀ T' d L ≃ Σ c : Choice, Cont T₀ (mkTree c) d (L + 1) :=
      { toFun := fun T'' =>
          ⟨toChoice T'', ⟨T''.1, T''.2.1, fun ℓ hℓ => by
            by_cases hℓL : ℓ ≤ L
            · rw [T''.2.2 ℓ hℓL, hmk_le _ ℓ hℓL]
            · have hEq : ℓ = L + 1 := by omega
              subst hEq; exact htoChoice_part T''⟩⟩
        invFun := fun ⟨c, T''⟩ =>
          ⟨T''.1, T''.2.1, fun ℓ hℓ => (T''.2.2 ℓ (by omega)).trans (hmk_le c ℓ hℓ)⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨c, ⟨T'', hAg, hEq⟩⟩ => by
          have hc : toChoice ⟨T'', hAg, fun ℓ hℓ => (hEq ℓ (by omega)).trans (hmk_le c ℓ hℓ)⟩ = c := by
            have hS : (Finset.univ.erase d).filter (fun e => T''.Rel (L + 1) e d) =
                (Finset.univ.erase d).filter (fun e => (mkTree c).Rel (L + 1) e d) := by
              congr 1; funext e; unfold Tree.Rel; rw [hEq (L + 1) le_rfl]
            cases c with
            | none =>
              have hnot : ¬ ((Finset.univ.erase d).filter fun e => T''.Rel (L + 1) e d).Nonempty := by
                rw [hS, hmk_filter none]; simp
              exact dif_neg hnot
            | some B =>
              have hSeq : (Finset.univ.erase d).filter (fun e => T''.Rel (L + 1) e d) = B.1 :=
                hS.trans (hmk_filter (some B))
              have hne : ((Finset.univ.erase d).filter fun e => T''.Rel (L + 1) e d).Nonempty :=
                hSeq ▸ (hblk_valid B.1 B.2).2.2.2.2
              dsimp only [toChoice]
              rw [dif_pos hne]
              congr 1
              exact Subtype.ext hSeq
          exact sigma_cont_ext hc rfl }
    rw [← e.symm.hasSum_iff]
    have hfiber : ∀ c : Choice,
        HasSum (fun T'' : Cont T₀ (mkTree c) d (L + 1) =>
          tailMass γ (e.symm ⟨c, T''⟩).1 d L)
          (seat γ (mkTree c) d L (Finset.univ.erase d)) := by
      intro c
      have hih := ih (L + 1) (mkTree c) (hmk_agrees c) (by omega)
      have hmul := hih.mul_left (seat γ (mkTree c) d L (Finset.univ.erase d))
      rw [mul_one] at hmul
      refine hmul.congr_fun fun T'' => ?_
      change tailMass γ T''.1 d L =
        seat γ (mkTree c) d L (Finset.univ.erase d) * tailMass γ T''.1 d (L + 1)
      rw [tailMass_eq_seat_mul_tailMass_succ hγ T''.1 d L]
      congr 1
      exact seat_congr_part γ d L (Finset.univ.erase d)
        (T''.2.2 L (Nat.le_succ L)) (T''.2.2 (L + 1) le_rfl)
    have hsum_choices : HasSum (fun c : Choice => seat γ (mkTree c) d L (Finset.univ.erase d)) 1 := by
      have hfin := hasSum_fintype (fun c : Choice => seat γ (mkTree c) d L (Finset.univ.erase d))
      convert hfin using 1
      symm
      rw [Fintype.sum_option]
      have hnone : seat γ (mkTree none) d L (Finset.univ.erase d) = γ / (γ + (A.card : ℝ)) := by
        unfold seat
        have h0 : (Finset.univ.erase d).filter (fun e => (mkTree none).Rel L e d) = A := by
          ext e
          dsimp only [A]
          rw [Finset.mem_filter, Finset.mem_filter]
          unfold Tree.Rel
          rw [hmk_le none L le_rfl]
        have h1 : (Finset.univ.erase d).filter (fun e => (mkTree none).Rel (L + 1) e d) = ∅ :=
          hmk_filter none
        rw [h0, h1]; simp
      have hsome : ∀ B : {B : Finset (Fin D) // B ∈ blocks},
          seat γ (mkTree (some B)) d L (Finset.univ.erase d) =
            (B.1.card : ℝ) / (γ + (A.card : ℝ)) := by
        intro B
        unfold seat
        have h0 : (Finset.univ.erase d).filter (fun e => (mkTree (some B)).Rel L e d) = A := by
          ext e
          dsimp only [A]
          rw [Finset.mem_filter, Finset.mem_filter]
          unfold Tree.Rel
          rw [hmk_le (some B) L le_rfl]
        have h1 : (Finset.univ.erase d).filter (fun e => (mkTree (some B)).Rel (L + 1) e d) = B.1 :=
          hmk_filter (some B)
        have hpos : 0 < B.1.card := Finset.Nonempty.card_pos (hblk_valid B.1 B.2).2.2.2.2
        rw [h0, h1]
        dsimp only
        rw [if_pos hpos]
      rw [hnone, Finset.sum_congr rfl fun B _ => hsome B]
      rw [← Finset.sum_div, ← add_div]
      have hcards : ∑ B : {B : Finset (Fin D) // B ∈ blocks}, (B.1.card : ℝ) = (A.card : ℝ) := by
        rw [← Nat.cast_sum]
        congr 1
        rw [Finset.univ_eq_attach, Finset.sum_attach (f := Finset.card)]
        have hdisj : Set.PairwiseDisjoint (blocks : Set (Finset (Fin D))) id := by
          intro B₁ hB₁ B₂ hB₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          apply hne
          have hv1 := hblk_valid B₁ hB₁
          have hv2 := hblk_valid B₂ hB₂
          ext y
          constructor
          · intro hy1
            exact hv2.2.2.1 x hx2 y (hv1.1 y hy1) (hv1.2.1 x hx1 y hy1)
          · intro hy2
            exact hv1.2.2.1 x hx1 y (hv2.1 y hy2) (hv2.2.1 x hx2 y hy2)
        have hbiUnion : blocks.biUnion id = A := by
          ext x
          simp only [Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨B, hB, hxB⟩
            have hv := hblk_valid B hB
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hv.1 x hxB, Finset.mem_univ _⟩, hv.2.2.2.1 x hxB⟩
          · intro hxA
            have hxne : x ≠ d := (Finset.mem_erase.mp (Finset.mem_filter.mp hxA).1).1
            exact ⟨blk x, Finset.mem_image_of_mem blk hxA,
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ _⟩,
                (T₀.part (L + 1)).refl x⟩⟩
        change (∑ u ∈ blocks, (id u).card) = A.card
        rw [← Finset.card_biUnion hdisj, hbiUnion]
      rw [hcards]
      exact div_self (by positivity)
    exact hasSum_sigma_of_nonneg (fun p => tailMass_nonneg hγ (e.symm p).1 d L) hsum_choices hfiber

lemma hasSum_tailMass {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (d : Fin D) (T₀ : NestedCRP.Tree D)
    (L : ℕ) (T' : NestedCRP.Tree D) (hT' : T₀.AgreesOff d T') :
    HasSum (fun T'' : Cont T₀ T' d L => tailMass γ T''.1 d L) 1 :=
  hasSum_tailMass_aux hγ d T₀ T₀.sepLevel L T' hT' (Nat.le_add_left _ _)

def restrictTree {D : ℕ} (T : NestedCRP.Tree (D + 1)) : NestedCRP.Tree D where
  part ℓ := (T.part ℓ).comap Fin.castSucc
  root := top_unique fun a b _ => by
    change (T.part 0).r a.castSucc b.castSucc
    rw [T.root]; trivial
  antitone := fun _ _ h _ _ hab => T.antitone h hab
  separated := by
    obtain ⟨L, hL⟩ := T.separated
    refine ⟨L, le_bot_iff.mp fun a b hab => ?_⟩
    have h : (T.part L).r a.castSucc b.castSucc := hab
    rw [hL] at h
    exact Fin.castSucc_injective D h

def extendSetoid {D : ℕ} (T : NestedCRP.Tree D) (ℓ : ℕ) : Setoid (Fin (D + 1)) where
  r a b :=
    (a = Fin.last D ∧ b = Fin.last D) ∨
    ∃ (a' b' : Fin D), a = a'.castSucc ∧ b = b'.castSucc ∧ T.Rel ℓ a' b'
  iseqv :=
    { refl := fun a => by
        refine Fin.lastCases (Or.inl ⟨rfl, rfl⟩)
          (fun i => Or.inr ⟨i, i, rfl, rfl, (T.part ℓ).refl i⟩) a
      symm := by
        rintro a b (⟨rfl, rfl⟩ | ⟨a', b', rfl, rfl, hab⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨b', a', rfl, rfl, (T.part ℓ).symm hab⟩
      trans := by
        rintro a b c (⟨rfl, rfl⟩ | ⟨a', b', rfl, rfl, hab⟩)
          (⟨h1, h2⟩ | ⟨b'', c', h1, rfl, hbc⟩)
        · exact Or.inl ⟨rfl, h2⟩
        · exact absurd h1.symm (Fin.castSucc_ne_last b'')
        · exact absurd h1 (Fin.castSucc_ne_last b')
        · have hb : b' = b'' := Fin.castSucc_injective D h1
          subst hb
          exact Or.inr ⟨a', c', rfl, rfl, (T.part ℓ).trans hab hbc⟩ }

def extendTree {D : ℕ} (T : NestedCRP.Tree D) : NestedCRP.Tree (D + 1) where
  part ℓ := if ℓ = 0 then ⊤ else extendSetoid T ℓ
  root := by simp
  antitone := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha; simp
    · have hb : b ≠ 0 := by omega
      simp only [ha, hb, ↓reduceIte]
      rintro x y (⟨rfl, rfl⟩ | ⟨x', y', rfl, rfl, hxy⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨x', y', rfl, rfl, T.antitone hab hxy⟩
  separated := by
    refine ⟨max 1 T.sepLevel, le_bot_iff.mp fun a b hab => ?_⟩
    have h0 : max 1 T.sepLevel ≠ 0 := by omega
    have hpart : (if max 1 T.sepLevel = 0 then ⊤ else extendSetoid T (max 1 T.sepLevel)) =
        extendSetoid T (max 1 T.sepLevel) := if_neg h0
    rw [hpart] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨a', b', rfl, rfl, hrel⟩
    · rfl
    · rw [(rel_iff_eq_of_sepLevel_le T (le_max_right _ _) a' b').mp hrel]

lemma restrictTree_extendTree {D : ℕ} (T : NestedCRP.Tree D) :
    restrictTree (extendTree T) = T := by
  apply Tree.ext
  funext ℓ
  by_cases h0 : ℓ = 0
  · subst h0; rw [(restrictTree (extendTree T)).root, T.root]
  · apply Setoid.ext
    intro a b
    have hpart : (extendTree T).part ℓ = extendSetoid T ℓ := by
      simp [extendTree, h0]
    change ((extendTree T).part ℓ).r a.castSucc b.castSucc ↔ (T.part ℓ).r a b
    rw [hpart]
    change ((a.castSucc = Fin.last D ∧ b.castSucc = Fin.last D) ∨
      ∃ (a' b' : Fin D), a.castSucc = a'.castSucc ∧ b.castSucc = b'.castSucc ∧ T.Rel ℓ a' b') ↔
      (T.part ℓ).r a b
    constructor
    · rintro (⟨h, _⟩ | ⟨a', b', ha, hb, hrel⟩)
      · exact absurd h (Fin.castSucc_ne_last a)
      · have ha' := Fin.castSucc_injective D ha
        have hb' := Fin.castSucc_injective D hb
        subst ha'; subst hb'; exact hrel
    · intro hrel
      exact Or.inr ⟨a, b, rfl, rfl, hrel⟩

lemma restrictTree_eq_iff_agreesOff {D : ℕ} (T_prev : NestedCRP.Tree D)
    (T : NestedCRP.Tree (D + 1)) :
    restrictTree T = T_prev ↔ (extendTree T_prev).AgreesOff (Fin.last D) T := by
  constructor
  · rintro rfl ℓ a b ha hb
    obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
    obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
    have h := congrArg (fun S : NestedCRP.Tree D => S.Rel ℓ a' b')
      (restrictTree_extendTree (restrictTree T))
    exact iff_of_eq h
  · intro hAg
    apply Tree.ext
    funext ℓ
    apply Setoid.ext
    intro a b
    have h1 := hAg ℓ a.castSucc b.castSucc (Fin.castSucc_ne_last a) (Fin.castSucc_ne_last b)
    have h2 := congrArg (fun S : NestedCRP.Tree D => S.Rel ℓ a b) (restrictTree_extendTree T_prev)
    change T.Rel ℓ a.castSucc b.castSucc ↔ T_prev.Rel ℓ a b
    rw [← h1]
    exact iff_of_eq h2

lemma restrictTree_sepLevel_le {D : ℕ} (T : NestedCRP.Tree (D + 1)) :
    (restrictTree T).sepLevel ≤ T.sepLevel := by
  apply Nat.find_le
  apply le_bot_iff.mp
  intro a b hab
  have h : (T.part T.sepLevel).r a.castSucc b.castSucc := hab
  unfold Tree.sepLevel at h
  rw [Nat.find_spec T.separated] at h
  exact Fin.castSucc_injective D h

lemma ncrpMass_succ {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree (D + 1)) :
    ncrpMass γ T = ncrpMass γ (restrictTree T) * lastMass γ T (Fin.last D) := by
  unfold ncrpMass lastMass
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hsep := restrictTree_sepLevel_le T
    rw [← Finset.prod_range_mul_prod_Ico _ hsep]
    have htail : ∏ ℓ ∈ Finset.Ico (restrictTree T).sepLevel T.sepLevel,
        seat γ T i.castSucc ℓ (Finset.univ.filter fun e => e < i.castSucc) = 1 := by
      apply Finset.prod_eq_one
      intro ℓ hℓ
      apply seat_eq_one_of_alone hγ
      intro e he hrel
      have hlt : e < i.castSucc := (Finset.mem_filter.mp he).2
      have hne : e ≠ Fin.last D := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _))
      obtain ⟨e', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      have hrel' : (restrictTree T).Rel ℓ e' i := hrel
      rw [rel_iff_eq_of_sepLevel_le (restrictTree T) (Finset.mem_Ico.mp hℓ).1] at hrel'
      subst hrel'
      exact lt_irrefl _ hlt
    rw [htail, mul_one]
    apply Finset.prod_congr rfl
    intro ℓ _
    unfold seat
    have hcard : ∀ m,
        ((Finset.univ.filter fun e : Fin (D + 1) => e < i.castSucc).filter
            fun e => T.Rel m e i.castSucc).card =
        ((Finset.univ.filter fun e : Fin D => e < i).filter
            fun e => (restrictTree T).Rel m e i).card := by
      intro m
      refine Finset.card_bij (fun e he => e.castPred (ne_of_lt (lt_of_lt_of_le
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 (Fin.le_last _)))) ?_ ?_ ?_
      · intro e he
        have hlt : e < i.castSucc := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        have hrel : T.Rel m e i.castSucc := (Finset.mem_filter.mp he).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · exact Fin.castSucc_lt_castSucc_iff.mp (by simpa using hlt)
        · change T.Rel m (e.castPred _).castSucc i.castSucc
          simpa using hrel
      · intro e₁ h₁ e₂ h₂ heq
        have hne1 : e₁ ≠ Fin.last D := ne_of_lt (lt_of_lt_of_le
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2 (Fin.le_last _))
        have hne2 : e₂ ≠ Fin.last D := ne_of_lt (lt_of_lt_of_le
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2 (Fin.le_last _))
        have h1 : (e₁.castPred hne1).castSucc = e₁ := Fin.castSucc_castPred e₁ hne1
        have h2 : (e₂.castPred hne2).castSucc = e₂ := Fin.castSucc_castPred e₂ hne2
        rw [← h1, ← h2, heq]
      · intro j hj
        have hlt : j < i := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hrel : (restrictTree T).Rel m j i := (Finset.mem_filter.mp hj).2
        refine ⟨j.castSucc, ?_, Fin.castPred_castSucc⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hlt, hrel⟩
    rw [hcard ℓ, hcard (ℓ + 1)]
  · apply Finset.prod_congr rfl
    intro ℓ _
    have hset : (Finset.univ.filter fun e : Fin (D + 1) => e < Fin.last D) =
        Finset.univ.erase (Fin.last D) := by
      ext e
      simp [Fin.lt_last_iff_ne_last]
    rw [hset]

lemma ncrpMass_nonneg {D : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : NestedCRP.Tree D) :
    0 ≤ ncrpMass γ T :=
  Finset.prod_nonneg fun d _ => Finset.prod_nonneg fun ℓ _ => (seat_pos hγ T d ℓ _).le

lemma ncrp_hasSum_one_aux {γ : ℝ} (hγ : 0 < γ) :
    ∀ D : ℕ, HasSum (ncrpMass γ : NestedCRP.Tree D → ℝ) 1 := by
  intro D
  induction D with
  | zero =>
    let _ : Unique (NestedCRP.Tree 0) :=
      { default :=
          { part := fun _ => ⊤
            root := rfl
            antitone := fun _ _ _ => le_rfl
            separated := ⟨0, le_bot_iff.mp fun a _ _ => Fin.elim0 a⟩ }
        uniq := fun T => Tree.ext (funext fun ℓ => Setoid.ext fun a => Fin.elim0 a) }
    have hval : ncrpMass γ (default : NestedCRP.Tree 0) = 1 := by
      unfold ncrpMass; simp
    convert hasSum_unique (f := (ncrpMass γ : NestedCRP.Tree 0 → ℝ))
    exact hval.symm
  | succ D ih =>
    let e : NestedCRP.Tree (D + 1) ≃
        Σ T_prev : NestedCRP.Tree D, Cont (extendTree T_prev) (extendTree T_prev) (Fin.last D) 0 :=
      { toFun := fun T =>
          ⟨restrictTree T, ⟨T, (restrictTree_eq_iff_agreesOff (restrictTree T) T).mp rfl,
            fun ℓ hℓ => by
              have h0 : ℓ = 0 := Nat.eq_zero_of_le_zero hℓ
              subst h0; rw [T.root, (extendTree (restrictTree T)).root]⟩⟩
        invFun := fun ⟨_, T⟩ => T.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨T_prev, ⟨T, hAg, _⟩⟩ => by
          have hEq : restrictTree T = T_prev := (restrictTree_eq_iff_agreesOff T_prev T).mpr hAg
          exact sigma_cont_ext hEq rfl }
    rw [← e.symm.hasSum_iff]
    refine hasSum_sigma_of_nonneg (fun p => ncrpMass_nonneg hγ (e.symm p)) ih fun T_prev => ?_
    have htail := hasSum_tailMass hγ (Fin.last D) (extendTree T_prev) 0 (extendTree T_prev)
      (fun _ _ _ _ _ => Iff.rfl)
    have hmul := htail.mul_left (ncrpMass γ T_prev)
    rw [mul_one] at hmul
    refine hmul.congr_fun fun T'' => ?_
    have hEq : restrictTree T''.1 = T_prev :=
      (restrictTree_eq_iff_agreesOff T_prev T''.1).mpr T''.2.1
    change ncrpMass γ T''.1 = ncrpMass γ T_prev * tailMass γ T''.1 (Fin.last D) 0
    rw [tailMass_zero hγ, ncrpMass_succ hγ, hEq]

end NestedCRPSolM2

theorem solution {D : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    (∀ T : NestedCRP.Tree D, 0 < ncrpMass γ T) ∧ HasSum (ncrpMass γ : NestedCRP.Tree D → ℝ) 1 ∧
      ∀ (T : NestedCRP.Tree D) (ℓ : ℕ) (d : Fin D),
        ((T.block ℓ d).image (T.block (ℓ + 1))).card ≤ D := by
  refine ⟨?_, NestedCRPSolM2.ncrp_hasSum_one_aux hγ D, ?_⟩
  · intro T
    unfold ncrpMass
    exact Finset.prod_pos fun d _ => Finset.prod_pos fun ℓ _ =>
      NestedCRPSolM2.seat_pos hγ T d ℓ _
  · intro T ℓ d
    exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans (by simp))
