-- Prove2me | solution 1 for AgnosticTNS.Aux.C515.tree_contraction_complexity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:11.828068+00:00
-- url     : https://prove2.me/submissions/c2df84e6-a05a-418a-be49-1efce32fc133

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
import Definitions.hex_ea.hex_25.Def_AgnosticTNS_LearningSequence
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open AgnosticTNS AgnosticTNS.Supplement
namespace AgnosticTNS.Aux.C515pf

variable {n : ℕ}

def mergeP (P : Finset (Finset (Fin n))) (s : Finset (Fin n) × Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  insert (s.1 ∪ s.2) ((P.erase s.1).erase s.2)

lemma contrParts_take_succ (steps : List (Finset (Fin n) × Finset (Fin n))) (k : ℕ)
    (hk : k < steps.length) :
    contrParts (steps.take (k+1)) = mergeP (contrParts (steps.take k)) steps[k] := by
  unfold contrParts
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  rfl

structure IsPart (P : Finset (Finset (Fin n))) : Prop where
  ne : ∀ X ∈ P, X.Nonempty
  disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
  cover : ∀ v, ∃ X ∈ P, v ∈ X

lemma isPart_init : IsPart (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX; simp only [Finset.mem_image] at hX; obtain ⟨v, _, rfl⟩ := hX; simp
  · intro X hX Y hY hXY
    simp only [Finset.mem_image] at hX hY
    obtain ⟨v, _, rfl⟩ := hX; obtain ⟨w, _, rfl⟩ := hY
    simp only [Finset.disjoint_singleton]
    intro h; exact hXY (by rw [h])
  · intro v; exact ⟨{v}, by simp, by simp⟩

lemma card_init : (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))).card = n := by
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp

lemma eq_of_mem_inter {P : Finset (Finset (Fin n))} (hP : IsPart P) {X Y : Finset (Fin n)}
    (hX : X ∈ P) (hY : Y ∈ P) (h : (X ∩ Y).Nonempty) : X = Y := by
  by_contra hne
  have := hP.disj X hX Y hY hne
  rw [Finset.disjoint_iff_inter_eq_empty] at this
  rw [this] at h; simp at h

lemma isPart_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : IsPart (mergeP P (A, B)) := by
  unfold mergeP
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · exact (hP.ne A hA).mono Finset.subset_union_left
    · exact hP.ne X hX
  · intro X hX Y hY hXY
    simp only [Finset.mem_insert, Finset.mem_erase] at hX hY
    have key : ∀ Z, Z ≠ B → Z ≠ A → Z ∈ P → Disjoint (A ∪ B) Z := by
      intro Z h1 h2 hZ
      rw [Finset.disjoint_union_left]
      exact ⟨hP.disj A hA Z hZ (Ne.symm h2), hP.disj B hB Z hZ (Ne.symm h1)⟩
    rcases hX with rfl | ⟨hX1, hX2, hX⟩ <;> rcases hY with rfl | ⟨hY1, hY2, hY⟩
    · exact absurd rfl hXY
    · exact key Y hY1 hY2 hY
    · exact (key X hX1 hX2 hX).symm
    · exact hP.disj X hX Y hY hXY
  · intro v
    obtain ⟨X, hX, hv⟩ := hP.cover v
    by_cases h1 : X = A
    · subst h1; exact ⟨X ∪ B, by simp, Finset.mem_union_left _ hv⟩
    by_cases h2 : X = B
    · subst h2; exact ⟨A ∪ X, by simp, Finset.mem_union_right _ hv⟩
    exact ⟨X, by simp [h1, h2, hX], hv⟩

lemma card_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : (mergeP P (A, B)).card + 1 = P.card := by
  unfold mergeP
  have hnot : A ∪ B ∉ (P.erase A).erase B := by
    intro h
    simp only [Finset.mem_erase] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := eq_of_mem_inter hP h3 hA (by
      obtain ⟨a, ha⟩ := hP.ne A hA
      exact ⟨a, Finset.mem_inter.2 ⟨Finset.mem_union_left _ ha, ha⟩⟩)
    have hBsub : B ⊆ A := this ▸ Finset.subset_union_right
    obtain ⟨b, hb⟩ := hP.ne B hB
    exact hAB (eq_of_mem_inter hP hA hB ⟨b, Finset.mem_inter.2 ⟨hBsub hb, hb⟩⟩)
  rw [Finset.card_insert_of_notMem hnot]
  have hBA : B ∈ P.erase A := Finset.mem_erase.2 ⟨Ne.symm hAB, hB⟩
  rw [Finset.card_erase_of_mem hBA, Finset.card_erase_of_mem hA]
  have : 2 ≤ P.card := by
    have : ({A, B} : Finset _) ⊆ P := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair hAB] at this; exact this
  omega

/-- one-step coarsening -/
lemma coarse_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) {X Y : Finset (Fin n)} (hX : X ∈ mergeP P (A, B)) (hY : Y ∈ P)
    (h : (X ∩ Y).Nonempty) : Y ⊆ X := by
  unfold mergeP at hX
  simp only [Finset.mem_insert, Finset.mem_erase] at hX
  rcases hX with rfl | ⟨_, _, hX⟩
  · obtain ⟨v, hv⟩ := h
    rw [Finset.mem_inter, Finset.mem_union] at hv
    rcases hv with ⟨hvA | hvB, hvY⟩
    · rw [← eq_of_mem_inter hP hA hY ⟨v, Finset.mem_inter.2 ⟨hvA, hvY⟩⟩]
      exact Finset.subset_union_left
    · rw [← eq_of_mem_inter hP hB hY ⟨v, Finset.mem_inter.2 ⟨hvB, hvY⟩⟩]
      exact Finset.subset_union_right
  · rw [eq_of_mem_inter hP hX hY h]


section Seq
variable (steps : List (Finset (Fin n) × Finset (Fin n)))

def PP (k : ℕ) : Finset (Finset (Fin n)) := contrParts (steps.take k)
def sA (k : ℕ) : Finset (Fin n) := (steps.getD k (∅, ∅)).1
def sB (k : ℕ) : Finset (Fin n) := (steps.getD k (∅, ∅)).2
def sS (k : ℕ) : Finset (Fin n) := sA steps k ∪ sB steps k

def Valid : Prop := ∀ (k : ℕ) (hk : k < steps.length),
  steps[k].1 ∈ contrParts (steps.take k) ∧ steps[k].2 ∈ contrParts (steps.take k) ∧
    steps[k].1 ≠ steps[k].2

variable {steps}

lemma getD_eq {k : ℕ} (hk : k < steps.length) : steps.getD k (∅, ∅) = steps[k] :=
  List.getD_eq_getElem _ _ hk

lemma PP_succ {k : ℕ} (hk : k < steps.length) :
    PP steps (k+1) = mergeP (PP steps k) (sA steps k, sB steps k) := by
  unfold PP sA sB; rw [contrParts_take_succ _ _ hk, getD_eq hk]

lemma valid_k (hv : Valid steps) {k : ℕ} (hk : k < steps.length) :
    sA steps k ∈ PP steps k ∧ sB steps k ∈ PP steps k ∧ sA steps k ≠ sB steps k := by
  unfold sA sB PP; rw [getD_eq hk]; exact hv k hk

lemma PP_zero : PP steps 0 = Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n)) := by
  simp [PP, contrParts]

theorem inv (hv : Valid steps) : ∀ k ≤ steps.length, IsPart (PP steps k) ∧ (PP steps k).card + k = n := by
  intro k
  induction k with
  | zero => intro _; rw [PP_zero]; exact ⟨isPart_init, by rw [card_init, Nat.add_zero]⟩
  | succ k ih =>
    intro hk
    have hk' : k < steps.length := by omega
    obtain ⟨hP, hc⟩ := ih (by omega)
    obtain ⟨hA, hB, hAB⟩ := valid_k hv hk'
    rw [PP_succ hk']
    refine ⟨isPart_merge hP hA hB hAB, ?_⟩
    have := card_merge hP hA hB hAB; omega

lemma coarse (hv : Valid steps) {j : ℕ} : ∀ (t : ℕ), j + t ≤ steps.length →
    ∀ {X Y : Finset (Fin n)}, X ∈ PP steps (j + t) → Y ∈ PP steps j → (X ∩ Y).Nonempty → Y ⊆ X := by
  intro t
  induction t with
  | zero =>
    intro hk X Y hX hY h
    rw [eq_of_mem_inter (inv hv j (by omega)).1 hX hY h]
  | succ t ih =>
    intro hk X Y hX hY h
    have hk' : j + t < steps.length := by omega
    obtain ⟨v, hv'⟩ := h
    rw [Finset.mem_inter] at hv'
    obtain ⟨Z, hZ, hvZ⟩ := (inv hv (j+t) (by omega)).1.cover v
    have h1 := ih (by omega) hZ hY ⟨v, Finset.mem_inter.2 ⟨hvZ, hv'.2⟩⟩
    obtain ⟨hA, hB, _⟩ := valid_k hv hk'
    rw [show j + (t+1) = (j+t) + 1 by omega, PP_succ hk'] at hX
    have h2 := coarse_merge (inv hv (j+t) (by omega)).1 hA hB hX hZ ⟨v, Finset.mem_inter.2 ⟨hv'.1, hvZ⟩⟩
    exact h1.trans h2

lemma coarse' (hv : Valid steps) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps.length)
    {X Y : Finset (Fin n)} (hX : X ∈ PP steps k) (hY : Y ∈ PP steps j) (h : (X ∩ Y).Nonempty) :
    Y ⊆ X := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact coarse hv t hk hX hY h

lemma sS_mem (hv : Valid steps) {k : ℕ} (hk : k < steps.length) : sS steps k ∈ PP steps (k+1) := by
  rw [PP_succ hk]; simp [mergeP, sS]

lemma sS_card (hv : Valid steps) {k : ℕ} (hk : k < steps.length) : 2 ≤ (sS steps k).card := by
  obtain ⟨hA, hB, hAB⟩ := valid_k hv hk
  have hP := (inv hv k (by omega)).1
  unfold sS
  rw [Finset.card_union_of_disjoint (hP.disj _ hA _ hB hAB)]
  have := (hP.ne _ hA).card_pos; have := (hP.ne _ hB).card_pos; omega

lemma origin (hv : Valid steps) : ∀ k ≤ steps.length, ∀ X ∈ PP steps k,
    X.card = 1 ∨ ∃ j < k, sS steps j = X := by
  intro k
  induction k with
  | zero =>
    intro _ X hX; rw [PP_zero] at hX; simp only [Finset.mem_image] at hX
    obtain ⟨v, _, rfl⟩ := hX; left; simp
  | succ k ih =>
    intro hk X hX
    have hk' : k < steps.length := by omega
    rw [PP_succ hk'] at hX
    unfold mergeP at hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · right; exact ⟨k, by omega, rfl⟩
    · rcases ih (by omega) X hX with h | ⟨j, hj, h⟩
      · left; exact h
      · right; exact ⟨j, by omega, h⟩

lemma inj (hv : Valid steps) {j k : ℕ} (hjk : j < k) (hk : k < steps.length) :
    sS steps j ≠ sS steps k := by
  intro h
  obtain ⟨hA, hB, hAB⟩ := valid_k hv hk
  have hP := (inv hv k (by omega)).1
  have hSj := sS_mem hv (show j < steps.length by omega)
  obtain ⟨a, ha⟩ := hP.ne _ hA
  have haj : a ∈ sS steps j := h ▸ Finset.mem_union_left _ ha
  have h1 : sS steps j ⊆ sA steps k :=
    coarse' hv (show j + 1 ≤ k by omega) (by omega) hA hSj ⟨a, Finset.mem_inter.2 ⟨ha, haj⟩⟩
  obtain ⟨b, hb⟩ := hP.ne _ hB
  have hbA : b ∈ sA steps k := h1 (h ▸ Finset.mem_union_right _ hb)
  exact Finset.disjoint_left.1 (hP.disj _ hA _ hB hAB) hbA hb

lemma not_singleton_later (hv : Valid steps) {i j : ℕ} (hij : i < j) (hj : j < steps.length)
    {v : Fin n} (hv1 : v ∈ sS steps i) : sA steps j ≠ {v} ∧ sB steps j ≠ {v} := by
  obtain ⟨hA, hB, _⟩ := valid_k hv hj
  have hSi := sS_mem hv (show i < steps.length by omega)
  have hc := sS_card hv (show i < steps.length by omega)
  constructor
  · intro h
    have := coarse' hv (show i + 1 ≤ j by omega) (by omega) hA hSi
      ⟨v, Finset.mem_inter.2 ⟨by rw [h]; simp, hv1⟩⟩
    rw [h] at this; have := Finset.card_le_card this; simp at this; omega
  · intro h
    have := coarse' hv (show i + 1 ≤ j by omega) (by omega) hB hSi
      ⟨v, Finset.mem_inter.2 ⟨by rw [h]; simp, hv1⟩⟩
    rw [h] at this; have := Finset.card_le_card this; simp at this; omega

lemma consumer_lt (hv : Valid steps) {j i i' : ℕ} (hji : j < i) (hii' : i < i')
    (hi' : i' < steps.length) (h1 : sS steps j = sA steps i ∨ sS steps j = sB steps i)
    (h2 : sS steps j = sA steps i' ∨ sS steps j = sB steps i') : False := by
  obtain ⟨hA, hB, _⟩ := valid_k hv hi'
  have hmem : sS steps j ∈ PP steps i' := by rcases h2 with h | h <;> rw [h] <;> assumption
  have hSi := sS_mem hv (show i < steps.length by omega)
  have hsub : sS steps j ⊆ sS steps i := by
    rcases h1 with h | h <;> rw [h] <;> simp [sS]
  have hc := sS_card hv (show j < steps.length by omega)
  obtain ⟨a, ha⟩ : (sS steps j).Nonempty := Finset.card_pos.1 (by omega)
  have := coarse' hv (show i + 1 ≤ i' by omega) (by omega) hmem hSi
    ⟨a, Finset.mem_inter.2 ⟨ha, hsub ha⟩⟩
  exact inj hv hji (by omega) (Finset.Subset.antisymm hsub this)

lemma consumer_exists (hv : Valid steps) {j : ℕ} (hj : j < steps.length)
    (hnot : sS steps j ∉ PP steps steps.length) :
    ∃ i, j < i ∧ i < steps.length ∧ (sS steps j = sA steps i ∨ sS steps j = sB steps i) := by
  classical
  have hex : ∃ t, sS steps j ∉ PP steps (j + 1 + t) := ⟨steps.length - (j+1), by
    rw [show j + 1 + (steps.length - (j+1)) = steps.length by omega]; exact hnot⟩
  set m := Nat.find hex with hm
  have hspec : sS steps j ∉ PP steps (j + 1 + m) := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hspec; exact hspec (sS_mem hv hj)
  have hmin : sS steps j ∈ PP steps (j + 1 + (m - 1)) := by
    have := Nat.find_min hex (show m - 1 < m by omega); simpa using this
  have hle : m ≤ steps.length - (j+1) := Nat.find_min' hex (by
    rw [show j + 1 + (steps.length - (j+1)) = steps.length by omega]; exact hnot)
  refine ⟨j + m, by omega, by omega, ?_⟩
  rw [show j + 1 + (m - 1) = j + m by omega] at hmin
  rw [show j + 1 + m = (j + m) + 1 by omega, PP_succ (show j + m < steps.length by omega)] at hspec
  by_contra hc
  push Not at hc
  apply hspec
  unfold mergeP
  simp only [Finset.mem_insert, Finset.mem_erase]
  right; exact ⟨hc.2, hc.1, hmin⟩

end Seq
lemma le_foldr_max : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max l x hx).trans (le_max_right _ _)

end AgnosticTNS.Aux.C515pf

namespace AgnosticTNS.Aux.C515pf
open AgnosticTNS AgnosticTNS.Supplement

def VS {n : ℕ} (G : SimpleGraph (Fin n)) (steps : List (Finset (Fin n) × Finset (Fin n))) : Prop :=
  ∀ (k : ℕ) (hk : k < steps.length),
      steps[k].1 ∈ contrParts (steps.take k) ∧ steps[k].2 ∈ contrParts (steps.take k) ∧
      steps[k].1 ≠ steps[k].2 ∧ ∃ u ∈ steps[k].1, ∃ v ∈ steps[k].2, G.Adj u v

lemma VS_valid {n : ℕ} {G : SimpleGraph (Fin n)} {steps : List (Finset (Fin n) × Finset (Fin n))}
    (h : VS G steps) : Valid steps :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.1, (h k hk).2.2.1⟩

lemma final_parts {n : ℕ} {G : SimpleGraph (Fin n)} {steps : List (Finset (Fin n) × Finset (Fin n))}
    (h : VS G steps) : IsPart (contrParts steps) ∧ (contrParts steps).card + steps.length = n := by
  have hI := inv (VS_valid h) steps.length le_rfl
  have hP : PP steps steps.length = contrParts steps := by simp [PP]
  rwa [hP] at hI

lemma exists_VS {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    ∀ k, k + 1 ≤ n → ∃ steps : List (Finset (Fin n) × Finset (Fin n)), steps.length = k ∧ VS G steps := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl, fun k hk => absurd hk (by simp)⟩
  | succ k ih =>
    intro hk
    obtain ⟨steps, hlen, hvs⟩ := ih (by omega)
    have hI := final_parts hvs
    have hc : 1 < (contrParts steps).card := by have := hI.2; omega
    obtain ⟨X, hX⟩ := Finset.card_pos.1 (by omega : 0 < (contrParts steps).card)
    obtain ⟨Y, hY, hYX⟩ := Finset.exists_mem_ne hc X
    obtain ⟨u, hu⟩ := hI.1.ne X hX
    obtain ⟨v, hv'⟩ := hI.1.ne Y hY
    have hvX : v ∉ X := fun h => Finset.disjoint_left.1 (hI.1.disj Y hY X hX hYX) hv' h
    obtain ⟨p⟩ := hG.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑X : Set (Fin n))
      (by simpa using hu) (by simpa using hvX)
    obtain ⟨Z, hZ, hbZ⟩ := hI.1.cover d.toProd.2
    have hZX : X ≠ Z := by
      rintro rfl; exact hd2 (by simpa using hbZ)
    refine ⟨steps ++ [(X, Z)], by simp [hlen], ?_⟩
    intro k' hk'
    simp only [List.length_append, List.length_singleton] at hk'
    rcases Nat.lt_or_ge k' steps.length with h | h
    · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
      exact hvs k' h
    · have he : k' = steps.length := by omega
      subst he
      rw [List.getElem_concat_length rfl, List.take_append_of_le_length le_rfl, List.take_length]
      exact ⟨hX, hZ, hZX, d.toProd.1, by simpa using hd1, d.toProd.2, hbZ, d.adj⟩

lemma exists_cs {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 1 ≤ n) :
    ∃ steps, IsContractionSeq G steps := by
  obtain ⟨steps, hlen, hvs⟩ := exists_VS hG (n - 1) (by omega)
  refine ⟨steps, hvs, ?_⟩
  have hI := final_parts hvs
  have h1 : (contrParts steps).card = 1 := by have := hI.2; omega
  intro S hS u _ v _
  obtain ⟨X, hX, hvX⟩ := hI.1.cover v
  obtain ⟨W, hW⟩ := Finset.card_eq_one.1 h1
  rw [hW, Finset.mem_singleton] at hS hX
  rw [hS, ← hX]; exact hvX

end AgnosticTNS.Aux.C515pf

namespace AgnosticTNS.Aux.C515pf
open AgnosticTNS AgnosticTNS.Supplement

lemma foldr_max_le : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) → l.foldr max 0 ≤ B
  | [], _, _ => by simp
  | a :: l, B, h => by
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (foldr_max_le l B (fun x hx => h x (by simp [hx])))

lemma contrParts_append {n : ℕ} (steps : List (Finset (Fin n) × Finset (Fin n)))
    (s : Finset (Fin n) × Finset (Fin n)) :
    contrParts (steps ++ [s]) = mergeP (contrParts steps) s := by
  unfold contrParts
  rw [List.foldl_append]
  rfl

lemma sum_merge {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) (f : Finset (Fin n) → ℕ) :
    (∑ X ∈ mergeP P (A, B), f X) + f A + f B = f (A ∪ B) + ∑ X ∈ P, f X := by
  unfold mergeP
  have hnot : A ∪ B ∉ (P.erase A).erase B := by
    intro h
    simp only [Finset.mem_erase] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := eq_of_mem_inter hP h3 hA (by
      obtain ⟨a, ha⟩ := hP.ne A hA
      exact ⟨a, Finset.mem_inter.2 ⟨Finset.mem_union_left _ ha, ha⟩⟩)
    have hBsub : B ⊆ A := this ▸ Finset.subset_union_right
    obtain ⟨b, hb⟩ := hP.ne B hB
    exact hAB (eq_of_mem_inter hP hA hB ⟨b, Finset.mem_inter.2 ⟨hBsub hb, hb⟩⟩)
  have hBA : B ∈ P.erase A := Finset.mem_erase.2 ⟨Ne.symm hAB, hB⟩
  rw [Finset.sum_insert hnot, add_assoc, add_assoc, add_comm (f A) (f B), ← add_assoc
    (∑ x ∈ (P.erase A).erase B, f x), Finset.sum_erase_add _ _ hBA, Finset.sum_erase_add _ _ hA]

/-- Merging a part `A` whose only cut edge `e` goes to `B` removes `e` from the cut of `B`. -/
lemma cut_merge_le {n : ℕ} (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (e : G.edgeSet) (heA : cut G A ⊆ {e}) {u v : Fin n} (hu : u ∈ A) (hv : v ∈ B)
    (he : e.1 = s(u, v)) :
    (cut G (A ∪ B)).card + 1 ≤ (cut G B).card := by
  classical
  have heB : e ∈ cut G B := by
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, hv, u, Finset.disjoint_left.1 hAB hu, by rw [he, Sym2.eq_swap]⟩
  have hsub : cut G (A ∪ B) ⊆ (cut G B).erase e := by
    intro f hf
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      not_or] at hf
    obtain ⟨a, ha, b, ⟨hbA, hbB⟩, hfab⟩ := hf
    have hfe : f ≠ e := by
      rintro rfl
      rw [he] at hfab
      rcases Sym2.eq_iff.mp hfab with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hbB (h2 ▸ hv)
      · rename_i h1; exact hbA (h1 ▸ hu)
    rcases ha with ha | ha
    · have : f ∈ cut G A := by
        simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, ha, b, hbA, hfab⟩
      exact absurd (Finset.mem_singleton.1 (heA this)) hfe
    · refine Finset.mem_erase.2 ⟨hfe, ?_⟩
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, ha, b, hbB, hfab⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem heB] at this
  have := Finset.card_pos.2 ⟨e, heB⟩
  omega

lemma card_cut_singleton_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (cut G {v}).card ≤ G.degree v := by
  classical
  rw [← G.card_incidenceFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at he
  obtain ⟨e', he', rfl⟩ := he
  simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he'
  obtain ⟨u, rfl, w, -, h⟩ := he'
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_sep_iff]
  exact ⟨e'.2, by rw [h]; exact Sym2.mem_mk_left _ _⟩

lemma exists_steps {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    ∀ k, k + 1 ≤ n → ∃ steps : List (Finset (Fin n) × Finset (Fin n)), steps.length = k ∧
      VS T steps ∧ (∀ X ∈ contrParts steps, (cut T X).card ≤ T.maxDegree) ∧
      (∑ X ∈ contrParts steps, (cut T X).card) + 2 ≤ 2 * (contrParts steps).card ∧
      ∀ s ∈ steps, (cut T (s.1 ∪ s.2)).card ≤ T.maxDegree - 1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro hn
    have h0 : contrParts ([] : List (Finset (Fin n) × Finset (Fin n))) =
        Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n)) := by simp [contrParts]
    refine ⟨[], rfl, fun k hk => absurd hk (by simp), ?_, ?_, by simp⟩
    · intro X hX
      rw [h0, Finset.mem_image] at hX
      obtain ⟨v, -, rfl⟩ := hX
      exact (card_cut_singleton_le T v).trans (T.degree_le_maxDegree v)
    · rw [h0, card_init, Finset.sum_image (fun a _ b _ h => by simpa using h)]
      have h1 : ∑ v : Fin n, (cut T {v}).card ≤ ∑ v : Fin n, T.degree v :=
        Finset.sum_le_sum fun v _ => card_cut_singleton_le T v
      rw [T.sum_degrees_eq_twice_card_edges] at h1
      have h2 := hT.card_edgeFinset
      rw [Fintype.card_fin] at h2
      omega
  | succ k ih =>
    intro hk
    obtain ⟨steps, hlen, hvs, hb, hsum, hst⟩ := ih (by omega)
    have hI := final_parts hvs
    set P := contrParts steps with hPdef
    have hc : 1 < P.card := by have := hI.2; omega
    obtain ⟨X, hX, hXc⟩ : ∃ X ∈ P, (cut T X).card ≤ 1 := by
      by_contra h
      push Not at h
      have := Finset.card_nsmul_le_sum P (fun X => (cut T X).card) 2 (fun X hX => h X hX)
      rw [smul_eq_mul] at this
      omega
    obtain ⟨Y, hY, hYX⟩ := Finset.exists_mem_ne hc X
    obtain ⟨u, hu⟩ := hI.1.ne X hX
    obtain ⟨v, hv'⟩ := hI.1.ne Y hY
    have hvX : v ∉ X := fun h => Finset.disjoint_left.1 (hI.1.disj Y hY X hX hYX) hv' h
    obtain ⟨p⟩ := hT.isConnected.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑X : Set (Fin n))
      (by simpa using hu) (by simpa using hvX)
    obtain ⟨B, hB, hbB⟩ := hI.1.cover d.toProd.2
    have hXB : X ≠ B := by
      rintro rfl; exact hd2 (by simpa using hbB)
    have hd1' : d.toProd.1 ∈ X := by simpa using hd1
    set e : T.edgeSet := ⟨s(d.toProd.1, d.toProd.2), d.adj⟩ with he
    have heX : e ∈ cut T X := by
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, hd1', _, by simpa using hd2, rfl⟩
    have heA : cut T X ⊆ {e} := fun f hf =>
      Finset.mem_singleton.2 (Finset.card_le_one.1 hXc f hf e heX)
    have hm := cut_merge_le T (hI.1.disj X hX B hB hXB) e heA hd1' hbB rfl
    have hbBΔ := hb B hB
    have hXpos := Finset.card_pos.2 ⟨e, heX⟩
    have hP' : contrParts (steps ++ [(X, B)]) = mergeP P (X, B) := contrParts_append _ _
    have hsm := sum_merge hI.1 hX hB hXB (fun Z => (cut T Z).card)
    have hcm := card_merge hI.1 hX hB hXB
    refine ⟨steps ++ [(X, B)], by simp [hlen], ?_, ?_, ?_, ?_⟩
    · intro k' hk'
      simp only [List.length_append, List.length_singleton] at hk'
      rcases Nat.lt_or_ge k' steps.length with h | h
      · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
        exact hvs k' h
      · have he' : k' = steps.length := by omega
        subst he'
        rw [List.getElem_concat_length rfl, List.take_append_of_le_length le_rfl, List.take_length]
        exact ⟨hX, hB, hXB, d.toProd.1, hd1', d.toProd.2, hbB, d.adj⟩
    · rw [hP']
      intro Z hZ
      unfold mergeP at hZ
      simp only [Finset.mem_insert, Finset.mem_erase] at hZ
      rcases hZ with rfl | ⟨_, _, hZ⟩
      · omega
      · exact hb Z hZ
    · rw [hP']
      omega
    · intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hst s hs
      · rw [List.mem_singleton] at hs
        subst hs
        simp only
        omega

lemma exists_seq {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 1 ≤ n) : ∃ steps, IsContractionSeq T steps ∧
      contrComplexity T steps ≤ T.maxDegree - 1 := by
  obtain ⟨steps, hlen, hvs, -, -, hst⟩ := exists_steps T hT (n - 1) (by omega)
  refine ⟨steps, ⟨hvs, ?_⟩, ?_⟩
  · have hI := final_parts hvs
    have h1 : (contrParts steps).card = 1 := by have := hI.2; omega
    intro S hS u _ v _
    obtain ⟨X, hX, hvX⟩ := hI.1.cover v
    obtain ⟨W, hW⟩ := Finset.card_eq_one.1 h1
    rw [hW, Finset.mem_singleton] at hS hX
    rw [hS, ← hX]; exact hvX
  · unfold contrComplexity
    apply foldr_max_le
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact hst s hs

end AgnosticTNS.Aux.C515pf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.C515pf in
theorem solution {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 ≤ n) :
    (∃ steps, IsContractionSeq T steps ∧ contrComplexity T steps ≤ T.maxDegree - 1) ∧
      cc T ≤ T.maxDegree - 1 := by
  obtain ⟨steps, hcs, hc⟩ := exists_seq T hT (by omega)
  refine ⟨⟨steps, hcs, hc⟩, ?_⟩
  unfold cc
  have hmem : contrComplexity T steps ∈
      {c | ∃ steps, IsContractionSeq T steps ∧ contrComplexity T steps = c} := ⟨steps, hcs, rfl⟩
  exact (Nat.sInf_le hmem).trans hc
