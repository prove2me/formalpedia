-- Prove2me | solution 1 for AuctionMatroidInt.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:22:01.941812+00:00
-- url     : https://prove2.me/submissions/f0f96cf0-c346-47ec-bc86-5a4def5bfb02

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_38.hex_0b.Def_AuctionMatroidInt_IsMaxBase

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Basic

open CombOpt.MatroidPolytope

variable {α : Type*} [DecidableEq α]

/-- Any independent subset of `A` extends to a basis of `A`. -/
lemma exists_basis_extend [Fintype α] (I : Finset α → Prop) (A J : Finset α) (hJ : I J)
    (hJA : J ⊆ A) : ∃ B, IsBasisOf I A B ∧ J ⊆ B := by
  classical
  let C : Finset (Finset α) := A.powerset.filter (fun J' => J ⊆ J' ∧ I J')
  have hne : C.Nonempty := ⟨J, by simp [C, hJA, hJ]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C Finset.card hne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, ⟨hB.1, hB.2.2, ?_⟩, hB.2.1⟩
  intro J' hBJ' hJ'A hJ'
  have : J' ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hJ'A, hB.2.1.trans hBJ', hJ'⟩
  have := hmax J' this
  exact (Finset.eq_of_subset_of_card_le hBJ' this).symm

end AuctionMatroidInt.Dev.Basic
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Conv

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma aug (I : Finset α → Prop) (hI : IsMatroid I) (A B : Finset α) (hA : I A) (hB : I B)
    (h : A.card < B.card) : ∃ e ∈ B, e ∉ A ∧ I (insert e A) := by
  obtain ⟨BA, hBA, hABA⟩ := exists_basis_extend I (A ∪ B) A hA Finset.subset_union_left
  obtain ⟨BB, hBB, hBBB⟩ := exists_basis_extend I (A ∪ B) B hB Finset.subset_union_right
  have hc := hI.2 _ _ _ hBA hBB
  have hlt : A.card < BA.card := by
    have := Finset.card_le_card hBBB
    omega
  obtain ⟨e, heBA, heA⟩ : ∃ e ∈ BA, e ∉ A := by
    by_contra hcon
    push_neg at hcon
    have := Finset.card_le_card (show BA ⊆ A from hcon)
    omega
  have heAB := hBA.1 heBA
  rcases Finset.mem_union.mp heAB with h1 | h1
  · exact absurd h1 heA
  · exact ⟨e, h1, heA, hI.1.2 _ _ (Finset.insert_subset heBA hABA) hBA.2.1⟩

/-- The matroid on `α` with independent sets `I`. -/
noncomputable def toIM (I : Finset α → Prop) (hI : IsMatroid I) : IndepMatroid α :=
  IndepMatroid.ofFinset (Set.univ : Set α) I hI.1.1
    (fun A B hB hAB => hI.1.2 A B hAB hB) (fun A B hA hB h => aug I hI A B hA hB h)
    (fun _ _ => Set.subset_univ _)

noncomputable def toM (I : Finset α → Prop) (hI : IsMatroid I) : Matroid α := (toIM I hI).matroid

lemma toM_indep (I : Finset α → Prop) (hI : IsMatroid I) (F : Finset α) :
    (toM I hI).Indep (F : Set α) ↔ I F := by
  have h := IndepMatroid.ofFinset_indep (Set.univ : Set α) I hI.1.1
    (fun A B hB hAB => hI.1.2 A B hAB hB) (fun A B hA hB h => aug I hI A B hA hB h)
    (fun _ _ => Set.subset_univ _) (I := F)
  exact h

lemma toM_isBase (I : Finset α → Prop) (hI : IsMatroid I) (B : Finset α) :
    (toM I hI).IsBase (B : Set α) ↔ IsBasisOf I Finset.univ B := by
  rw [Matroid.isBase_iff_maximal_indep]
  constructor
  · rintro ⟨hind, hmax⟩
    refine ⟨Finset.subset_univ _, (toM_indep I hI B).mp hind, ?_⟩
    intro J' hBJ' _ hJ'
    have := hmax ((toM_indep I hI J').mpr hJ') (by exact_mod_cast hBJ')
    exact ((Finset.coe_subset.mp (by exact_mod_cast this)).antisymm hBJ')
  · rintro ⟨_, hB, hmax⟩
    refine ⟨(toM_indep I hI B).mpr hB, ?_⟩
    intro J hJ hBJ
    have hfin : J.Finite := Set.toFinite J
    have := hmax hfin.toFinset (by simpa using hBJ) (Finset.subset_univ _)
      ((toM_indep I hI _).mp (by simpa using hJ))
    intro x hx
    have : x ∈ hfin.toFinset := by simpa using hx
    rw [‹hfin.toFinset = B›] at this
    exact_mod_cast this

lemma sym_exchange_set {M : Matroid α} {B1 B2 : Set α} (hB1 : M.IsBase B1) (hB2 : M.IsBase B2)
    {s : α} (hs1 : s ∈ B1) (hs2 : s ∉ B2) :
    ∃ e, e ∈ B2 ∧ e ∉ B1 ∧ M.IsBase (insert e B1 \ {s}) ∧ M.IsBase (insert s B2 \ {e}) := by
  have hsE : s ∈ M.E := hB1.subset_ground hs1
  have hC := hB2.fundCircuit_isCircuit hsE hs2
  have hK := Matroid.fundCocircuit_isCocircuit hs1 hB1
  have hne : (M.fundCircuit s B2 ∩ M.fundCocircuit s B1).Nonempty :=
    ⟨s, Matroid.mem_fundCircuit _ _ _, Matroid.mem_fundCocircuit _ _ _⟩
  obtain ⟨e, he, hes⟩ := (hC.isCocircuit_inter_nontrivial hK hne).exists_ne s
  have heC : e ∈ M.fundCircuit s B2 := he.1
  have heK : e ∈ M.fundCocircuit s B1 := he.2
  have he2 : e ∈ B2 := by
    rcases Set.mem_insert_iff.mp (Matroid.fundCircuit_subset_insert M s B2 heC) with h | h
    · exact absurd h hes
    · exact h
  have he1 : e ∉ B1 := by
    rcases Set.mem_insert_iff.mp (Matroid.fundCocircuit_subset_insert_compl M s B1 heK) with h | h
    · exact absurd h hes
    · exact fun h' => h.2 h'
  refine ⟨e, he2, he1, ?_, ?_⟩
  · have h1 : s ∈ M.fundCircuit e B1 := (hB1.mem_fundCocircuit_iff_mem_fundCircuit).mp heK
    have heE : e ∈ M.E := hB2.subset_ground he2
    have hind := (hB1.indep.mem_fundCircuit_iff (by rwa [hB1.closure_eq]) he1).mp h1
    exact hB1.exchange_isBase_of_indep' hs1 he1 hind
  · have h1 : e ∈ M.fundCircuit s B2 := heC
    have hind := (hB2.indep.mem_fundCircuit_iff (by rwa [hB2.closure_eq]) hs2).mp h1
    exact hB2.exchange_isBase_of_indep' he2 hs2 hind

lemma sym_exchange (I : Finset α → Prop) (hI : IsMatroid I) (B1 B2 : Finset α)
    (h1 : IsBasisOf I Finset.univ B1) (h2 : IsBasisOf I Finset.univ B2) (s : α) (hs1 : s ∈ B1)
    (hs2 : s ∉ B2) :
    ∃ e ∈ B2, e ∉ B1 ∧ IsBasisOf I Finset.univ ((insert e B1).erase s) ∧
      IsBasisOf I Finset.univ ((insert s B2).erase e) := by
  have hB1 := (toM_isBase I hI B1).mpr h1
  have hB2 := (toM_isBase I hI B2).mpr h2
  obtain ⟨e, he2, he1, hb1, hb2⟩ := sym_exchange_set hB1 hB2 (by exact_mod_cast hs1)
    (by exact_mod_cast hs2)
  refine ⟨e, by exact_mod_cast he2, by exact_mod_cast he1, ?_, ?_⟩
  · rw [← toM_isBase I hI]; simpa [Finset.coe_erase, Finset.coe_insert] using hb1
  · rw [← toM_isBase I hI]; simpa [Finset.coe_erase, Finset.coe_insert] using hb2

lemma weight_swap (c : α → ℝ) (X : Finset α) (a b : α) (ha : a ∉ X) (hb : b ∈ X) :
    weight c ((insert a X).erase b) = weight c X + c a - c b := by
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  unfold weight
  rw [Finset.erase_insert_of_ne hab, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h)),
    Finset.sum_erase_eq_sub hb]
  ring

end AuctionMatroidInt.Dev.Conv
end

section
set_option autoImplicit false

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv

theorem chk_lemma_2_2 {α : Type*} [Fintype α] [DecidableEq α] (I : Finset α → Prop)
    (hI : CombOpt.MatroidPolytope.IsMatroid I) (S : Finset α) (p p' : α → ℝ)
    (hle : ∀ e, p e ≤ p' e) (heq : ∀ e ∈ S, p e = p' e)
    (hS : ∃ B, IsMinBase I p B ∧ S ⊆ B) :
    ∃ B, IsMinBase I p' B ∧ S ⊆ B := by
  obtain ⟨B, hBmin, hSB⟩ := hS
  classical
  -- candidate p'-minimum bases
  let bases : Finset (Finset α) := Finset.univ.filter (IsBasisOf I Finset.univ)
  have hbne : bases.Nonempty := by
    obtain ⟨B0, hB0, _⟩ := exists_basis_extend I Finset.univ ∅ hI.1.1 (Finset.empty_subset _)
    exact ⟨B0, by simp [bases, hB0]⟩
  obtain ⟨Bm, hBm, hBmmin⟩ := Finset.exists_min_image bases (weight p') hbne
  have hBm' : IsBasisOf I Finset.univ Bm := by simpa [bases] using hBm
  let good : Finset (Finset α) := bases.filter (fun X => weight p' X ≤ weight p' Bm)
  have hgne : good.Nonempty := ⟨Bm, by simp [good, hBm]⟩
  obtain ⟨B', hB'g, hB'max⟩ := Finset.exists_max_image good (fun X => (S ∩ X).card) hgne
  have hB'b : IsBasisOf I Finset.univ B' := by simpa [good, bases] using (Finset.mem_filter.mp hB'g).1
  have hB'w : weight p' B' ≤ weight p' Bm := (Finset.mem_filter.mp hB'g).2
  have hmin' : ∀ X, IsBasisOf I Finset.univ X → weight p' B' ≤ weight p' X := fun X hX =>
    hB'w.trans (hBmmin X (by simpa [bases] using hX))
  refine ⟨B', ⟨hB'b, hmin'⟩, ?_⟩
  by_contra hnot
  obtain ⟨s, hsS, hsB'⟩ := Finset.not_subset.mp hnot
  have hsB : s ∈ B := hSB hsS
  obtain ⟨e, heB', heB, hb1, hb2⟩ := sym_exchange I hI B B' hBmin.1 hB'b s hsB hsB'
  have heS : e ∉ S := fun h => heB (hSB h)
  -- p s ≤ p e
  have h1 := hBmin.2 _ hb1
  have hw1 : weight p ((insert e B).erase s) = weight p B + p e - p s :=
    weight_swap p B e s heB hsB
  have hps : p s ≤ p e := by linarith
  have hw2 : weight p' ((insert s B').erase e) = weight p' B' + p' s - p' e :=
    weight_swap p' B' s e hsB' heB'
  have hle2 : weight p' ((insert s B').erase e) ≤ weight p' B' := by
    have := heq s hsS
    have := hle e
    linarith
  have hgood : (insert s B').erase e ∈ good := by
    simp only [good, bases, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hb2, hle2.trans hB'w⟩
  have hcard := hB'max _ hgood
  have hsub : insert s (S ∩ B') ⊆ S ∩ (insert s B').erase e := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine Finset.mem_inter.mpr ⟨hsS, Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_self _ _⟩⟩
      exact fun h => heS (h ▸ hsS)
    · obtain ⟨hxS, hxB⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hxS, Finset.mem_erase.mpr
        ⟨fun h => heS (h ▸ hxS), Finset.mem_insert_of_mem hxB⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => hsB' (Finset.mem_inter.mp h).2)] at this
  omega

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_2_2 := @AuctionMatroidInt.chk_lemma_2_2
