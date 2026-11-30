-- Prove2me | solution 1 for B66P01_03.nearest_basis_for_a_prescribed_family_of_fundamental_circuits
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:26:50.178778+00:00
-- url     : https://prove2.me/submissions/44641458-14f7-4c2a-9229-9d86affc8b94

import Definitions.hex_33.hex_33.Def_B66P0103

open B66P01_03
private theorem inV {α : Type*} [DecidableEq α] {k} (C : Fin k → Finset α) (x : α) :
    x ∈ carrier C ↔ ∃ i, x∈C i := by simp [carrier]
private theorem facts {α : Type*} [DecidableEq α] {k} {C : Fin k → Finset α} {f : Fin k → α}
    (hf : ∀ i, exclusive C i (f i)) :
    Function.Injective f ∧ (retained C f).card=(carrier C).card-k ∧
    ∀ i, (C i : Set α) \ {f i} ⊆ (↑(retained C f) : Set α) := by
  classical
  have inj : Function.Injective f := fun i j h => (hf i).2 j (h ▸ (hf j).1)
  have sub : Finset.univ.image f ⊆ carrier C := by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact (inV _ _).2 ⟨i,(hf i).1⟩
  refine ⟨inj,by simp [retained,Finset.card_sdiff_of_subset sub,Finset.card_image_of_injective _ inj],?_⟩
  intro i x hx; refine Finset.mem_sdiff.mpr ⟨(inV _ _).2 ⟨i,hx.1⟩,?_⟩
  rintro h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact hx.2 (congrArg f ((hf j).2 i hx.1))
private theorem spans {α : Type*} [DecidableEq α] {k} {C : Fin k → Finset α} (M : Matroid α)
    (hc : ∀ i, M.IsCircuit (↑(C i))) {f : Fin k → α} (hf : ∀ i, exclusive C i (f i)) :
    (↑(carrier C) : Set α) ⊆ M.closure (↑(retained C f)) := by
  intro x hx; obtain ⟨i,hi⟩ := (inV _ _).1 hx
  exact M.closure_subset_closure ((facts hf).2.2 i) ((hc i).subset_closure_sdiff_singleton (f i) hi)
private theorem unpack {α : Type*} [DecidableEq α] {k} {C : Fin k → Finset α} {M : Matroid α}
    (hc : Function.Injective C) {J : Finset α} (real : realizes M C J) :
    ∃ f, (∀ i, exclusive C i (f i)) ∧ retained C f ⊆ J := by
  classical
  choose f mem out eq using real.2
  have uniq {i j : Fin k} (h : f i=f j) : i=j := hc (Finset.coe_inj.mp ((eq i).trans ((congrArg (fun x => M.fundCircuit x (↑J)) h).trans (eq j).symm)))
  refine ⟨f,fun i => ⟨mem i,fun j h => ?_⟩,?_⟩
  · exact uniq ((M.fundCircuit_subset_insert (f j) (↑J) (eq j ▸ h)).resolve_right (out i))
  · intro x hx
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i,hi⟩ := (inV _ _).1 hv
    have hi' : x ∈ M.fundCircuit (f i) (↑J) := by rw [←eq i]; exact hi
    have hh := M.fundCircuit_subset_insert (f i) (↑J) hi'
    exact hh.resolve_left fun he => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩)
private theorem rankNec {α : Type*} [DecidableEq α] {k} {C : Fin k → Finset α} {M : Matroid α}
    (hc : ∀ i, M.IsCircuit (↑(C i))) (distinct : Function.Injective C)
    {J : Finset α} (real : realizes M C J) : M.eRk (↑(carrier C))=((carrier C).card-k : ℕ) := by
  classical
  obtain ⟨f,hf,sj⟩ := unpack distinct real
  have si := real.1.indep.subset (show (↑(retained C f) : Set α) ⊆ ↑J from sj)
  have sub : (↑(retained C f) : Set α) ⊆ ↑(carrier C) := Finset.sdiff_subset
  have hb := si.isBasis_of_subset_of_subset_closure sub (spans M hc hf)
  simpa [(facts hf).2.1] using hb.eRk_eq_encard

private theorem greedySpec {α : Type*} [DecidableEq α] (M : Matroid α) (l : List α)
    (S : Finset α) (hs : M.Indep (↑S)) :
    let J := greedy M S l; M.Indep (↑J) ∧ S⊆J ∧ J ⊆ S ∪ l.toFinset ∧
      ∀ x∈l, M.Indep (↑(insert x J)) → x∈J := by
  classical
  induction l generalizing S with
  | nil => exact ⟨hs,Finset.Subset.rfl,by simp [greedy],by simp⟩
  | cons x l ih =>
    let T := if M.Indep (↑(insert x S) : Set α) then insert x S else S
    have ht : M.Indep (↑T) := by dsimp [T]; split <;> assumption
    have st : S⊆T := by dsimp [T]; split <;> simp
    have ts : T⊆insert x S := by dsimp [T]; split <;> simp
    have same : greedy M S (x::l) = greedy M T l := by rfl
    rw [same]; obtain ⟨ind,tj,jt,maxi⟩ := ih T ht
    refine ⟨ind,st.trans tj,?_,?_⟩
    · intro y hy; rcases Finset.mem_union.mp (jt hy) with h|h
      · rcases Finset.mem_insert.mp (ts h) with e|e
        · subst y; simp
        · exact Finset.mem_union_left _ e
      · exact Finset.mem_union_right _ (by simp only [List.toFinset_cons]; exact Finset.mem_insert_of_mem h)
    · intro y hy h; rcases List.mem_cons.mp hy with rfl|h'
      · have hi : M.Indep (↑(insert y S)) := h.subset (Finset.insert_subset_insert y (st.trans tj))
        exact tj (by dsimp only [T]; rw [if_pos hi]; exact Finset.mem_insert_self _ _)
      · exact maxi y h' h
private theorem greedyBase {α : Type*} [DecidableEq α] (M : Matroid α) (B S : Finset α)
    (base : M.IsBase (↑B)) (hs : M.Indep (↑S)) :
    let J := greedy M S B.toList; M.IsBase (↑J) ∧ S⊆J ∧ J⊆S∪B := by
  classical
  obtain ⟨ind,sj,js,maxi⟩ := greedySpec M B.toList S hs
  let J := greedy M S B.toList
  obtain ⟨H,hH,jh,hj⟩ := ind.exists_isBase_subset_union_isBase base
  have eq : H=(↑J : Set α) := Set.Subset.antisymm (fun x hx => by
    rcases hj hx with y|y
    · exact y
    · apply maxi x (Finset.mem_toList.mpr y)
      exact hH.indep.subset (by intro z hz; rcases Finset.mem_insert.mp hz with rfl|h; exact hx; exact jh h)) jh
  exact ⟨eq ▸ hH,sj,by simpa using js⟩
private theorem offCount {α : Type*} [DecidableEq α] {k} {C : Fin k → Finset α} (B : Finset α)
    {f : Fin k → α} (hf : ∀ i, exclusive C i (f i)) :
    (retained C f \ B).card=(carrier C \ B).card-(Finset.univ.filter fun i => f i∉B).card := by
  classical
  let U := (Finset.univ.filter fun i => f i∉B).image f
  have sub : U ⊆ carrier C \ B := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨(inV _ _).2 ⟨i,(hf i).1⟩,(Finset.mem_filter.mp hi).2⟩
  have eq : retained C f \ B = (carrier C \ B) \ U := by ext x; simp [U,retained]; aesop
  rw [eq,Finset.card_sdiff_of_subset sub,Finset.card_image_of_injective _ (facts hf).1]
private theorem extend {α : Type*} [DecidableEq α] [Finite α] {k} {C : Fin k → Finset α} {M : Matroid α}
    (hc : ∀ i, M.IsCircuit (↑(C i))) (distinct : Function.Injective C) (B : Finset α) (base : M.IsBase (↑B))
    (rank : M.eRk (↑(carrier C))=((carrier C).card-k : ℕ)) {f : Fin k → α} (pref : preferred C B f) :
    let S := retained C f; let J := greedy M S B.toList
    realizes M C J ∧ (J \ B).card=(S \ B).card ∧ ∀ J', realizes M C J' → (J \ B).card≤(J' \ B).card := by
  classical
  let S := retained C f; let J := greedy M S B.toList
  have hf := fun i => (pref i).1
  have sub : (↑S : Set α) ⊆ ↑(carrier C) := Finset.sdiff_subset
  have basis := (M.isRkFinite_of_finite (carrier C).finite_toSet).isBasis_of_subset_closure_of_subset_of_encard_le (spans M hc hf) sub (by simp [S,rank,(facts hf).2.1])
  obtain ⟨jb,sj,js⟩ := greedyBase M B S base basis.indep
  have eq : J\B=S\B := by
    ext x; constructor
    · intro h; obtain ⟨h,n⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (js h)).resolve_right n,n⟩
    · intro h; exact Finset.mem_sdiff.mpr ⟨sj (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
  refine ⟨⟨jb,fun i => ?_⟩,congrArg Finset.card eq,?_⟩
  · have ci : (C i : Set α) ⊆ insert (f i) (↑J) := by
      intro x hx; by_cases h : x=f i
      · exact Or.inl h
      · exact Or.inr (sj ((facts hf).2.2 i ⟨hx,h⟩))
    have out : f i∉J := by
      intro hin; have incl : (C i : Set α) ⊆ ↑J := ci.trans (Set.insert_subset hin Set.Subset.rfl)
      exact (hc i).dep.not_indep (jb.indep.subset incl)
    exact ⟨f i,(hf i).1,out,(hc i).eq_fundCircuit_of_subset jb.indep ci⟩
  · intro A hA; obtain ⟨g,hg,ga⟩ := unpack distinct hA
    have card := Finset.card_le_card (show Finset.univ.filter (fun i => g i∉B) ⊆ Finset.univ.filter (fun i => f i∉B) from by
      intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pref i).2 ⟨g i,hg i,(Finset.mem_filter.mp hi).2⟩⟩)
    have final := Finset.card_le_card (Finset.sdiff_subset_sdiff_left (u:=B) ga)
    change (J\B).card≤(A\B).card
    rw [eq]; change (retained C f\B).card≤_; rw [offCount B hf]
    rw [offCount B hg] at final; omega

theorem solution {α : Type*} [DecidableEq α] [Finite α] {k : ℕ} (M : Matroid α) (C : Fin k → Finset α)
    (hc : ∀ i, M.IsCircuit (↑(C i))) (distinct : Function.Injective C) (B : Finset α) (base : M.IsBase (↑B)) :
    ((∃ J, B66P01_03.realizes M C J) ↔
      (∀ i, ∃ x, B66P01_03.exclusive C i x) ∧ M.eRk (↑(B66P01_03.carrier C))=((B66P01_03.carrier C).card-k : ℕ)) ∧
    ((∀ i, ∃ x, B66P01_03.exclusive C i x) → ∃ f, B66P01_03.preferred C B f) ∧
    (∀ f, B66P01_03.preferred C B f → M.eRk (↑(B66P01_03.carrier C))=((B66P01_03.carrier C).card-k : ℕ) →
      let S := B66P01_03.retained C f; let J := B66P01_03.greedy M S B.toList;
      B66P01_03.realizes M C J ∧ (J\B).card=(S\B).card ∧ ∀ J', B66P01_03.realizes M C J' → (J\B).card≤(J'\B).card) := by
  classical
  have pick : (∀ i, ∃ x, exclusive C i x) → ∃ f, preferred C B f := by
    intro h; have one (i : Fin k) : ∃ x, exclusive C i x ∧ ((∃ y,exclusive C i y ∧ y∉B) → x∉B) := by
      by_cases p : ∃ y,exclusive C i y ∧ y∉B
      · obtain ⟨x,h,n⟩ := p; exact ⟨x,h,fun _ => n⟩
      · obtain ⟨x,h⟩ := h i; exact ⟨x,h,fun he => (p he).elim⟩
    choose f hf using one; exact ⟨f,hf⟩
  refine ⟨⟨?_,?_⟩,pick,fun f hf rank => extend hc distinct B base rank hf⟩
  · rintro ⟨J,hJ⟩; obtain ⟨g,hg,_⟩ := unpack distinct hJ
    exact ⟨fun i => ⟨g i,hg i⟩,rankNec hc distinct hJ⟩
  · rintro ⟨p,rank⟩; obtain ⟨f,hf⟩ := pick p; exact ⟨_,(extend hc distinct B base rank hf).1⟩
