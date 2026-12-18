-- Prove2me | solution 1 for CoupledLayerCodes.coupled_layer_commute
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:07:26.758005+00:00
-- url     : https://prove2.me/submissions/edb03bf3-66a2-46f9-b660-dbde53bc3a9c

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

open Classical
open CoupledLayerCodes

private lemma sym1_self (a : Pauli1) : sym1 a a = 0 := by
  simp only [sym1]
  rcases a with ⟨x, z⟩
  fin_cases x <;> fin_cases z <;> decide

private lemma sym1_comm (a b : Pauli1) : sym1 a b = sym1 b a := by
  simp only [sym1]
  ring

private lemma sym1_add_left (a b c : Pauli1) : sym1 (a + b) c = sym1 a c + sym1 b c := by
  simp only [sym1, Prod.fst_add, Prod.snd_add]
  ring

private lemma sym1_smul_left (k : ZMod 2) (a b : Pauli1) : sym1 (k • a) b = k * sym1 a b := by
  simp only [sym1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma symp_comm {Ω : Type*} (P Q : Pauli Ω) : symp P Q = symp Q P := by
  simp only [symp, Finsupp.sum]
  have h1 : ∑ x ∈ P.support, sym1 (P x) (Q x) = ∑ x ∈ P.support ∪ Q.support, sym1 (P x) (Q x) := by
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Q.support))]
    intro x _ hx
    simp [Finsupp.notMem_support_iff.mp hx, sym1]
  have h2 : ∑ x ∈ Q.support, sym1 (Q x) (P x) = ∑ x ∈ P.support ∪ Q.support, sym1 (Q x) (P x) := by
    rw [Finset.sum_subset (Finset.subset_union_right (s₁ := P.support))]
    intro x _ hx
    simp [Finsupp.notMem_support_iff.mp hx, sym1]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun x _ => sym1_comm (P x) (Q x)

private lemma symp_add_left {Ω : Type*} (P₁ P₂ Q : Pauli Ω) :
    symp (P₁ + P₂) Q = symp P₁ Q + symp P₂ Q := by
  simp only [symp, Finsupp.sum]
  have h12 : ∑ x ∈ (P₁ + P₂).support, sym1 ((P₁ + P₂) x) (Q x) =
      ∑ x ∈ P₁.support ∪ P₂.support, sym1 (P₁ x + P₂ x) (Q x) := by
    rw [Finset.sum_subset Finsupp.support_add]
    · refine Finset.sum_congr rfl fun x _ => by simp
    · intro x _ hx
      simp [Finsupp.notMem_support_iff.mp hx, sym1]
  have h1 : ∑ x ∈ P₁.support, sym1 (P₁ x) (Q x) =
      ∑ x ∈ P₁.support ∪ P₂.support, sym1 (P₁ x) (Q x) := by
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := P₂.support))]
    intro x _ hx
    simp [Finsupp.notMem_support_iff.mp hx, sym1]
  have h2 : ∑ x ∈ P₂.support, sym1 (P₂ x) (Q x) =
      ∑ x ∈ P₁.support ∪ P₂.support, sym1 (P₂ x) (Q x) := by
    rw [Finset.sum_subset (Finset.subset_union_right (s₁ := P₁.support))]
    intro x _ hx
    simp [Finsupp.notMem_support_iff.mp hx, sym1]
  rw [h12, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => sym1_add_left (P₁ x) (P₂ x) (Q x)

private lemma symp_add_right {Ω : Type*} (P Q₁ Q₂ : Pauli Ω) :
    symp P (Q₁ + Q₂) = symp P Q₁ + symp P Q₂ := by
  rw [symp_comm, symp_add_left, symp_comm Q₁ P, symp_comm Q₂ P]

private lemma symp_zero_left {Ω : Type*} (Q : Pauli Ω) : symp 0 Q = 0 := by
  simp [symp]

private lemma symp_zero_right {Ω : Type*} (P : Pauli Ω) : symp P 0 = 0 := by
  rw [symp_comm, symp_zero_left]

private lemma symp_smul_left {Ω : Type*} (k : ZMod 2) (P Q : Pauli Ω) :
    symp (k • P) Q = k * symp P Q := by
  simp only [symp, Finsupp.sum]
  rw [Finset.sum_subset Finsupp.support_smul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [sym1_smul_left]
  · intro x _ hx
    simp [Finsupp.notMem_support_iff.mp hx, sym1]

private lemma symp_smul_right {Ω : Type*} (k : ZMod 2) (P Q : Pauli Ω) :
    symp P (k • Q) = k * symp P Q := by
  rw [symp_comm, symp_smul_left, symp_comm]

private lemma symp_sum_left {Ω ι : Type*} (s : Finset ι) (f : ι → Pauli Ω) (Q : Pauli Ω) :
    symp (∑ i ∈ s, f i) Q = ∑ i ∈ s, symp (f i) Q := by
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, symp_add_left, ih, Finset.sum_insert ha]

private lemma symp_sum_right {Ω ι : Type*} (P : Pauli Ω) (s : Finset ι) (f : ι → Pauli Ω) :
    symp P (∑ i ∈ s, f i) = ∑ i ∈ s, symp P (f i) := by
  rw [symp_comm, symp_sum_left]
  refine Finset.sum_congr rfl fun i _ => symp_comm _ _

private lemma symp_relabel {X Y : Type*} (σ : X → Y) (hσ : Function.Injective σ)
    (P Q : Pauli X) : symp (relabel σ P) (relabel σ Q) = symp P Q := by
  simp only [symp, relabel]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp [sym1]) (fun _ a b => sym1_add_left a b _)]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.mapDomain_apply hσ]

private lemma symp_relabel_disjoint {X Y Z : Type*} (σ₁ : X → Z) (σ₂ : Y → Z)
    (hdisj : ∀ x y, σ₁ x ≠ σ₂ y) (P : Pauli X) (Q : Pauli Y) :
    symp (relabel σ₁ P) (relabel σ₂ Q) = 0 := by
  simp only [symp, relabel, Finsupp.sum]
  refine Finset.sum_eq_zero fun z hz => ?_
  have hQ : Finsupp.mapDomain σ₂ Q z = 0 := by
    by_contra hne
    have hz2 : z ∈ (Finsupp.mapDomain σ₂ Q).support := Finsupp.mem_support_iff.mpr hne
    have h1 := Finsupp.mapDomain_support hz
    have h2 := Finsupp.mapDomain_support hz2
    rw [Finset.mem_image] at h1 h2
    rcases h1 with ⟨x, _, rfl⟩
    rcases h2 with ⟨y, _, hy⟩
    exact hdisj x y hy.symm
  simp [hQ, sym1]

private lemma sym1_vec_self (τ : PauliType) : sym1 τ.vec τ.vec = 0 := sym1_self _

private lemma sym1_vec_ne {τ₁ τ₂ : PauliType} (hne : τ₁ ≠ τ₂) : sym1 τ₁.vec τ₂.vec = 1 := by
  cases τ₁ <;> cases τ₂ <;> simp_all [PauliType.vec, sym1] <;> decide

private lemma pureType_apply {Ω : Type*} {τ : PauliType} {P : Pauli Ω}
    (hP : IsPureType τ P) (q : Ω) :
    (q ∈ P.support → P q = τ.vec) ∧ (q ∉ P.support → P q = 0) := by
  rcases hP with ⟨v, rfl⟩
  constructor
  · intro hq
    have hv : v q ≠ 0 := by
      intro h0
      apply Finsupp.mem_support_iff.mp hq
      simp [ofType, h0]
    have hv1 : v q = 1 := by
      have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hcases (v q) with h0 | h1
      · exact absurd h0 hv
      · exact h1
    simp [ofType, hv1]
  · intro hq
    exact Finsupp.notMem_support_iff.mp hq

private lemma symp_pureType_same {Ω : Type*} {τ : PauliType} {P Q : Pauli Ω}
    (hP : IsPureType τ P) (hQ : IsPureType τ Q) : symp P Q = 0 := by
  simp only [symp, Finsupp.sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  by_cases hq' : q ∈ Q.support
  · rw [(pureType_apply hP q).1 hq, (pureType_apply hQ q).1 hq', sym1_vec_self]
  · rw [(pureType_apply hQ q).2 hq']
    simp [sym1]

private lemma symp_pureType_ne_card {Ω : Type*} {τ₁ τ₂ : PauliType} {P Q : Pauli Ω}
    (hne : τ₁ ≠ τ₂) (hP : IsPureType τ₁ P) (hQ : IsPureType τ₂ Q) :
    symp P Q = ((P.support ∩ Q.support).card : ZMod 2) := by
  simp only [symp, Finsupp.sum]
  have hsub : P.support ∩ Q.support ⊆ P.support := Finset.inter_subset_left
  rw [← Finset.sum_subset hsub]
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_inter] at hq
    rw [(pureType_apply hP q).1 hq.1, (pureType_apply hQ q).1 hq.2, sym1_vec_ne hne]
  · intro q _ hq
    have hnq : q ∉ Q.support := fun h => hq (Finset.mem_inter_of_mem ‹_› h)
    rw [(pureType_apply hQ q).2 hnq]
    simp [sym1]

private lemma symp_lay_lay {Q1 Q2 T S : Type} (D : CLData Q1 Q2 T S)
    (q q' : Q2) (P P' : Pauli Q1) :
    symp (D.lay q P) (D.lay q' P') = if q = q' then symp P P' else 0 := by
  split_ifs with h
  · subst h
    exact symp_relabel _ (fun a b hab => by simpa using hab) P P'
  · exact symp_relabel_disjoint _ _ (fun a b hab => h (by simp at hab; exact hab.2)) P P'

private lemma symp_aux_aux {Q1 Q2 T S : Type} (D : CLData Q1 Q2 T S)
    (s s' : S) (P : Pauli (D.Qa s)) (P' : Pauli (D.Qa s')) :
    symp (D.aux s P) (D.aux s' P') =
      if h : s = s' then symp P (h ▸ P') else 0 := by
  split_ifs with h
  · subst h
    exact symp_relabel _ (fun a b hab => by simpa using hab) P P'
  · exact symp_relabel_disjoint _ _ (fun a b hab => by simp at hab; exact h hab.1) P P'

private lemma symp_lay_aux {Q1 Q2 T S : Type} (D : CLData Q1 Q2 T S)
    (q : Q2) (s : S) (P : Pauli Q1) (P' : Pauli (D.Qa s)) :
    symp (D.lay q P) (D.aux s P') = 0 :=
  symp_relabel_disjoint _ _ (fun _ _ h => by cases h) P P'

theorem solution {Q1 Q2 T S : Type} (D : CLData Q1 Q2 T S) (hD : D.IsValid) :
    (∀ P ∈ D.switchSet, ∀ P' ∈ D.switchSet, symp P P' = 0) ∧
    (∀ t q, D.hKeep t q ∈ D.S0) ∧
    (∀ t q s i, symp (D.hKeep t q) (D.hSwitch s i) =
      if q ∈ (D.f s).support then
        symp (D.h t) (D.e s i) + symp (D.Γ s (Sum.inl t)) (D.Γ s (Sum.inr i))
      else 0) ∧
    (∀ t q, ∀ P ∈ D.switchSet, symp (D.hKeep t q) P = 0) ∧
    D.group ≤ D.switched ∧ IsIsotropic D.group := by
  rcases hD with ⟨hh, hf, hτf, hτe, hΓ, hnbr⟩
  have hswitch_comm : ∀ s i s' i', symp (D.hSwitch s i) (D.hSwitch s' i') = 0 := by
    intro s i s' i'
    simp only [CLData.hSwitch, symp_add_left, symp_add_right]
    have h12 : symp (D.aux s (D.Γ s (Sum.inr i)))
        (∑ q' ∈ (D.f s').support, D.lay q' (D.e s' i')) = 0 := by
      rw [symp_sum_right]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [symp_comm, symp_lay_aux]
    have h21 : symp (∑ q ∈ (D.f s).support, D.lay q (D.e s i))
        (D.aux s' (D.Γ s' (Sum.inr i'))) = 0 := by
      rw [symp_sum_left]
      refine Finset.sum_eq_zero fun q _ => symp_lay_aux D q s' _ _
    have h22 : symp (∑ q ∈ (D.f s).support, D.lay q (D.e s i))
        (∑ q' ∈ (D.f s').support, D.lay q' (D.e s' i')) =
        ∑ q ∈ (D.f s).support ∩ (D.f s').support, symp (D.e s i) (D.e s' i') := by
      rw [symp_sum_left]
      have hsub : (D.f s).support ∩ (D.f s').support ⊆ (D.f s).support := Finset.inter_subset_left
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.mem_inter] at hq
        rw [symp_sum_right, Finset.sum_eq_single q]
        · rw [symp_lay_lay, if_pos rfl]
        · intro q' _ hne
          rw [symp_lay_lay, if_neg hne.symm]
        · intro hnq; exact absurd hq.2 hnq
      · intro q _ hq
        rw [symp_sum_right]
        refine Finset.sum_eq_zero fun q' _ => ?_
        have hne : q ≠ q' := fun heq => hq (Finset.mem_inter_of_mem ‹_› (heq ▸ ‹_›))
        rw [symp_lay_lay, if_neg hne]
    rw [h12, h21, h22]
    by_cases hs : s = s'
    · subst hs
      rw [symp_aux_aux, dif_pos rfl]
      rw [hΓ s (Sum.inr i) (Sum.inr i')]
      simp only [Sum.elim_inr]
      have he : symp (D.e s i) (D.e s i') = 0 :=
        symp_pureType_same (hτe s i) (hτe s i')
      simp [he]
    · rw [symp_aux_aux, dif_neg hs]
      have hlay : ∑ q ∈ (D.f s).support ∩ (D.f s').support, symp (D.e s i) (D.e s' i') = 0 := by
        by_cases hτ : D.τ s = D.τ s'
        · have he : symp (D.e s i) (D.e s' i') = 0 :=
            symp_pureType_same (hτ ▸ hτe s i) (hτe s' i')
          simp [he]
        · have hf0 : symp (D.f s) (D.f s') = 0 := hf s s'
          rw [symp_pureType_ne_card hτ (hτf s) (hτf s')] at hf0
          rw [Finset.sum_const, nsmul_eq_mul, hf0, zero_mul]
      rw [hlay]
      decide
  have hkeep_S0 : ∀ t q, D.hKeep t q ∈ D.S0 := by
    intro t q
    rw [CLData.hKeep]
    apply Submodule.add_mem
    · exact Submodule.subset_span (Or.inl ⟨(t, q), rfl⟩)
    · apply Submodule.sum_mem
      intro s _
      exact Submodule.subset_span (Or.inr ⟨(s, t), rfl⟩)
  have hkeep_switch_eq : ∀ t q s i, symp (D.hKeep t q) (D.hSwitch s i) =
      if q ∈ (D.f s).support then
        symp (D.h t) (D.e s i) + symp (D.Γ s (Sum.inl t)) (D.Γ s (Sum.inr i))
      else 0 := by
    intro t q s i
    simp only [CLData.hKeep, CLData.hSwitch, symp_add_left, symp_add_right]
    have h11 : symp (D.lay q (D.h t)) (D.aux s (D.Γ s (Sum.inr i))) = 0 := symp_lay_aux D q s _ _
    have h22 : symp (∑ s' ∈ D.nbr q, D.aux s' (D.Γ s' (Sum.inl t)))
        (∑ q' ∈ (D.f s).support, D.lay q' (D.e s i)) = 0 := by
      rw [symp_sum_left]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [symp_sum_right]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [symp_comm, symp_lay_aux]
    have h12 : symp (D.lay q (D.h t)) (∑ q' ∈ (D.f s).support, D.lay q' (D.e s i)) =
        if q ∈ (D.f s).support then symp (D.h t) (D.e s i) else 0 := by
      rw [symp_sum_right]
      split_ifs with hq
      · rw [Finset.sum_eq_single q]
        · rw [symp_lay_lay, if_pos rfl]
        · intro q' _ hne
          rw [symp_lay_lay, if_neg hne.symm]
        · intro hnq; exact absurd hq hnq
      · refine Finset.sum_eq_zero fun q' hq' => ?_
        have hne : q ≠ q' := fun heq => hq (heq ▸ hq')
        rw [symp_lay_lay, if_neg hne]
    have h21 : symp (∑ s' ∈ D.nbr q, D.aux s' (D.Γ s' (Sum.inl t)))
        (D.aux s (D.Γ s (Sum.inr i))) =
        if q ∈ (D.f s).support then symp (D.Γ s (Sum.inl t)) (D.Γ s (Sum.inr i)) else 0 := by
      rw [symp_sum_left]
      split_ifs with hq
      · have hs : s ∈ D.nbr q := (hnbr q s).mpr hq
        rw [Finset.sum_eq_single s]
        · rw [symp_aux_aux, dif_pos rfl]
        · intro s' _ hne
          rw [symp_aux_aux, dif_neg hne]
        · intro hns; exact absurd hs hns
      · refine Finset.sum_eq_zero fun s' hs' => ?_
        have hne : s' ≠ s := fun heq => hq ((hnbr q s).mp (heq ▸ hs'))
        rw [symp_aux_aux, dif_neg hne]
    rw [h11, h22, h12, h21, zero_add, add_zero]
    by_cases hq : q ∈ (D.f s).support <;> simp [hq, add_comm]
  have hkeep_switch : ∀ t q, ∀ P ∈ D.switchSet, symp (D.hKeep t q) P = 0 := by
    intro t q P hP
    rcases hP with ⟨s, i, rfl⟩
    rw [hkeep_switch_eq]
    split_ifs
    · rw [hΓ s (Sum.inl t) (Sum.inr i)]
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact CharTwo.add_self_eq_zero _
    · rfl
  have hgroup_le : D.group ≤ D.switched := by
    rw [CLData.group, Submodule.span_le]
    rintro P (⟨s, i, rfl⟩ | ⟨⟨t, q⟩, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨s, i, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨hkeep_S0 t q, hkeep_switch t q⟩)
  have hkeep_comm : ∀ t q t' q', symp (D.hKeep t q) (D.hKeep t' q') = 0 := by
    intro t q t' q'
    simp only [CLData.hKeep, symp_add_left, symp_add_right]
    have h12 : symp (D.lay q (D.h t)) (∑ s' ∈ D.nbr q', D.aux s' (D.Γ s' (Sum.inl t'))) = 0 := by
      rw [symp_sum_right]
      exact Finset.sum_eq_zero fun s' _ => symp_lay_aux D q s' _ _
    have h21 : symp (∑ s ∈ D.nbr q, D.aux s (D.Γ s (Sum.inl t))) (D.lay q' (D.h t')) = 0 := by
      rw [symp_sum_left]
      exact Finset.sum_eq_zero fun s _ => by rw [symp_comm, symp_lay_aux]
    have h11 : symp (D.lay q (D.h t)) (D.lay q' (D.h t')) = 0 := by
      rw [symp_lay_lay]
      split_ifs
      · exact hh t t'
      · rfl
    have h22 : symp (∑ s ∈ D.nbr q, D.aux s (D.Γ s (Sum.inl t)))
        (∑ s' ∈ D.nbr q', D.aux s' (D.Γ s' (Sum.inl t'))) = 0 := by
      rw [symp_sum_left]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [symp_sum_right]
      refine Finset.sum_eq_zero fun s' _ => ?_
      rw [symp_aux_aux]
      split_ifs with hs
      · subst hs
        rw [hΓ s (Sum.inl t) (Sum.inl t')]
        exact hh t t'
      · rfl
    rw [h11, h12, h21, h22]
    decide
  have hiso : IsIsotropic D.group := by
    have hgen : ∀ P ∈ D.switchSet ∪ Set.range (fun p : T × Q2 => D.hKeep p.1 p.2),
        ∀ Q ∈ D.switchSet ∪ Set.range (fun p : T × Q2 => D.hKeep p.1 p.2), symp P Q = 0 := by
      rintro P (⟨s, i, rfl⟩ | ⟨⟨t, q⟩, rfl⟩) Q (⟨s', i', rfl⟩ | ⟨⟨t', q'⟩, rfl⟩)
      · exact hswitch_comm s i s' i'
      · rw [symp_comm]; exact hkeep_switch t' q' _ ⟨s, i, rfl⟩
      · exact hkeep_switch t q _ ⟨s', i', rfl⟩
      · exact hkeep_comm t q t' q'
    intro x hx y hy
    rw [CLData.group] at hx hy
    induction hx using Submodule.span_induction with
    | mem P hP =>
      induction hy using Submodule.span_induction with
      | mem Q hQ => exact hgen P hP Q hQ
      | zero => exact symp_zero_right P
      | add Q₁ Q₂ _ _ ih₁ ih₂ => rw [symp_add_right, ih₁, ih₂, add_zero]
      | smul k Q _ ih => rw [symp_smul_right, ih, mul_zero]
    | zero => exact symp_zero_left y
    | add P₁ P₂ _ _ ih₁ ih₂ => rw [symp_add_left, ih₁, ih₂, add_zero]
    | smul k P _ ih => rw [symp_smul_left, ih, mul_zero]
  refine ⟨?_, hkeep_S0, hkeep_switch_eq, hkeep_switch, hgroup_le, hiso⟩
  rintro P ⟨s, i, rfl⟩ P' ⟨s', i', rfl⟩
  exact hswitch_comm s i s' i'
