-- Prove2me | solution 1 for AxiomaticProportionality.proposition_35_fpjr_profile
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:15:21.506006+00:00
-- url     : https://prove2.me/submissions/8c3c3fda-5ad4-46c6-87b3-4f8f3124843b

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_ca.hex_19.Def_AxiomaticProportionality_FullNotions

import Theorems.hex_0e.hex_2f.Thm_AxiomaticProportionality_lemma_9_witness_based_axioms
import Theorems.hex_ec.hex_18.Thm_AxiomaticProportionality_proposition_1_party_list_coincide

open AxiomaticProportionality

private theorem large_nonempty (I : Instance) (l : ℕ) (hl : 1 ≤ l) {S : Finset (Fin I.n)}
    (hh : I.IsLarge l S) : S.Nonempty := by
  by_contra hn
  have hp := Nat.mul_pos hl I.n_pos
  unfold Instance.IsLarge at hh
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, mul_zero] at hh
  omega

private theorem local_card {I J : Instance} {N : Finset (Fin I.n)} {T : Finset (Fin J.n)}
    {φ : Fin I.n → Fin J.n} (h : Set.BijOn φ (N : Set (Fin I.n)) (T : Set (Fin J.n))) :
    N.card = T.card := by
  simpa using h.ncard_eq

private theorem selected_renaming {I J : Instance} {N : Finset (Fin I.n)} {W U : Finset ℕ}
    (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ))
    (hw : W.image σ = U)
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j))) (i) (hin : i ∈ N) :
    (I.A i ∩ W).image σ = J.A (φ i) ∩ U ∧
      (I.A i ∩ W).card = (J.A (φ i) ∩ U).card := by
  have hs : W ⊆ I.relevant W N := Finset.subset_union_left
  have hx : (I.A i ∩ W).image σ = J.A (φ i) ∩ U := by
    ext c
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hw'⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_inter.mpr ⟨(he i hin a (hs hw')).mp ha, hw ▸ Finset.mem_image_of_mem _ hw'⟩
    · intro h
      obtain ⟨ha, hU⟩ := Finset.mem_inter.mp h
      rw [← hw] at hU
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp hU
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨(he i hin a (hs ha')).mpr ha, ha'⟩)
  refine ⟨hx, ?_⟩
  rw [← hx, Finset.card_image_of_injOn]
  exact hi.mono (fun _ h => hs (Finset.mem_inter.mp h).2)

private theorem alternative {I J : Instance} {N : Finset (Fin I.n)}
    {W U : Finset ℕ} (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ)) (hw : W.image σ = U)
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j)))
    (hU : J.IsCommittee U) (D : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ J.C ∧ B.card ≤ D.card ∧ (Disjoint W D → Disjoint U B) ∧
      ∀ i ∈ N, (I.A i ∩ D).card ≤ (J.A (φ i) ∩ B).card := by
  let R := I.relevant W N
  let B := (D ∩ R).image σ
  have hs : W ⊆ R := Finset.subset_union_left
  refine ⟨B, ?_, Finset.card_image_le.trans (Finset.card_le_card Finset.inter_subset_left), ?_, ?_⟩
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    rcases Finset.mem_union.mp (Finset.mem_inter.mp ha).2 with hm|hm
    · exact hU.1 (hw ▸ Finset.mem_image_of_mem σ hm)
    · obtain ⟨i,hin,ha'⟩ := Finset.mem_biUnion.mp hm
      exact J.A_subset _ ((he i hin a (Finset.mem_inter.mp ha).2).mp ha')
  · intro hd
    apply Finset.disjoint_left.mpr
    intro c hc hh
    rw [← hw] at hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨b,hb,heq⟩ := Finset.mem_image.mp hh
    have e : b = a := hi (Finset.mem_inter.mp hb).2 (hs ha) heq
    exact Finset.disjoint_left.mp hd (e.symm ▸ ha) (Finset.mem_inter.mp hb).1
  · intro i hin
    have hm : I.A i ∩ D ⊆ R := fun _ h =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hin,(Finset.mem_inter.mp h).1⟩)
    have hj : Set.InjOn σ (I.A i ∩ D : Finset ℕ) := hi.mono (fun _ h => hm h)
    rw [← Finset.card_image_of_injOn hj]
    apply Finset.card_le_card
    intro c hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha',hd⟩ := Finset.mem_inter.mp ha
    exact Finset.mem_inter.mpr ⟨(he i hin a (hm ha)).mp ha',
      Finset.mem_image_of_mem σ (Finset.mem_inter.mpr ⟨hd,hm ha⟩)⟩

private theorem unchanged_witness {f : ProportionalityNotion} {w : WitnessFn}
    (h : IsWitnessFunction f w) (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W)
    (N : Finset (Fin I.n)) (hn : N ∈ w I W)
    (A' : Fin I.n → Finset ℕ) (hA : ∀ i, A' i ⊆ I.C)
    (he : ∀ i ∈ N, A' i = I.A i) : W ∉ f (I.withProfile A' hA) := by
  let J := I.withProfile A' hA
  have hem : I.LocallyEmbeds J N W N W := by
    refine ⟨rfl,hw,hw,id,id,Set.bijOn_id _,Set.injOn_id _,?_,by simp,?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha|ha
      · exact Finset.mem_union_left _ ha
      obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,show a ∈ A' i by rwa [he i hi]⟩)
    · intro i hi a _
      change a ∈ I.A i ↔ a ∈ A' i
      rw [he i hi]
  have hh := h.2.2 I J W W N N rfl hn hem
  intro ha
  rw [(h.2.1 J W hw).mp ha] at hh
  exact hh

private theorem separate (I : Instance) (W : Finset ℕ)
    (hw : I.IsCommittee W) (hn : I.n = 2) (hk : I.k ≤ 3)
    (hrep : ∀ i, I.A i = ∅ ∨ 1 ≤ (I.A i ∩ W).card)
    (hd : ∀ i j, i ≠ j → Disjoint (I.A i) (I.A j)) : W ∈ Core I := by
  refine ⟨hw,?_⟩
  rintro ⟨N,T,⟨i,hi⟩,_,ha,hb⟩
  have htwo (j) (hj : j ∈ N) : 2 ≤ (I.A j ∩ T).card := by
    have h := hb j hj
    rcases hrep j with he|he
    · simp [he] at h
    · omega
  have hc : N.card ≤ 2 := (Finset.card_le_univ N).trans ((Fintype.card_fin _).trans hn).le
  have hcap : T.card * 2 ≤ 3 * N.card :=
    (congrArg (T.card * ·) hn.symm).le.trans (ha.trans (Nat.mul_le_mul_right N.card hk))
  have ht : 2 ≤ T.card := le_trans (htwo i hi) (Finset.card_le_card Finset.inter_subset_right)
  have hs : ¬ N ⊆ {i} := by
    intro he
    have heq := Finset.card_le_card he
    rw [Finset.card_singleton] at heq
    omega
  obtain ⟨j,hj,hne⟩ := Finset.not_subset.mp hs
  have hd' : Disjoint (I.A j ∩ T) (I.A i ∩ T) :=
    (hd j i (by simpa using hne)).mono Finset.inter_subset_left Finset.inter_subset_left
  have hu : (I.A j ∩ T ∪ I.A i ∩ T).card ≤ T.card := Finset.card_le_card
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  rw [Finset.card_union_of_disjoint hd'] at hu
  have hj2 := htwo j hj
  have hi2 := htwo i hi
  omega

private theorem two_necessary (f : ProportionalityNotion) (hcore : Refines Core f)
    (w : WitnessFn) (h : IsWitnessFunction f w)
    (I : Instance) (W : Finset ℕ) (hw : I.IsCommittee W)
    (hn : I.n = 2) (hk : I.k ≤ 3) (hr : ∀ i, 1 ≤ (I.A i ∩ W).card)
    (N : Finset (Fin I.n)) (hN : N ∈ w I W) : N = Finset.univ := by
  classical
  by_contra hne
  have hle : N.card ≤ 1 := by
    have hu : N.card < (Finset.univ : Finset (Fin I.n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
    have hu' : N.card < 2 := lt_of_lt_of_eq hu ((Finset.card_univ.trans (Fintype.card_fin _)).trans hn)
    omega
  let A' := fun i : Fin I.n => if i ∈ N then I.A i else ∅
  let hA : ∀ i, A' i ⊆ I.C := fun i => by by_cases hi : i ∈ N <;> simp [A',hi,I.A_subset]
  apply unchanged_witness h I W hw N hN A' hA (fun i hi => by simp [A',hi])
  apply hcore
  apply separate (I.withProfile A' hA) W hw hn hk
  · change ∀ i : Fin I.n, A' i = ∅ ∨ 1 ≤ (A' i ∩ W).card
    intro i
    by_cases hi : i ∈ N
    · exact Or.inr (by simpa [A',hi] using hr i)
    · exact Or.inl (by simp [A',hi])
  · change ∀ i j : Fin I.n, i ≠ j → Disjoint (A' i) (A' j)
    intro i j hij
    by_cases hi : i ∈ N
    · have hj : j ∉ N := fun hj => hij (Finset.card_le_one.mp hle i hi j hj)
      simp [A',hj]
    · simp [A',hi]

private theorem core_ref : Refines Core FPJR := by
  intro I W h
  refine ⟨h.1,?_⟩
  rintro b _ _ D N hn ⟨hD,ha,hg⟩
  by_contra! hx
  apply h.2
  refine ⟨N,D,hn,hD,hg,?_⟩
  intro i hi
  have hsub : I.A i ∩ W ⊆ I.groupWinners W N := fun _ hm => Finset.mem_biUnion.mpr ⟨i,hi,hm⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_lt_of_le hx (ha i hi))

private theorem negatives :
    ¬IndependenceOfApprovalSwaps FPJR ∧ ¬∃ w : WitnessFn, CohesivenessBased FPJR w := by
  classical
  let I : Instance := ⟨2,by decide,{0,1,2,3,4},fun i => if i.val = 0 then {0,3} else {1,4},
    fun _ => by split <;> decide,3,by decide,by decide⟩
  let W : Finset ℕ := {0,1,2}
  let A' : Fin I.n → Finset ℕ := fun i => if i.val = 0 then {0,3} else {0,4}
  let hA : ∀ i, A' i ⊆ I.C := by decide
  let J := I.withProfile A' hA
  let D : Finset ℕ := {0,3,4}
  let T : Finset (Fin J.n) := Finset.univ
  have hW : I.IsCommittee W := ⟨by decide,by decide⟩
  have hv : W ∈ FPJR I := core_ref I (separate I W hW rfl le_rfl (by decide) (by decide))
  have hf : W ∉ FPJR J := by
    intro he
    have h := he.2 2 (by decide) (by decide) D T ⟨⟨0,by decide⟩,Finset.mem_univ _⟩
      ⟨by decide,by decide,by decide⟩
    exact (by decide : (J.groupWinners W T).card < 2).not_ge h
  constructor
  · exact fun h => hf (h I W hv A' hA (by decide))
  · rintro ⟨w,hw⟩
    obtain ⟨N,hN⟩ := Set.nonempty_iff_ne_empty.mpr (mt (hw.1.2.1 J W hW).mpr hf)
    have hu := two_necessary FPJR core_ref w hw.1 J W hW rfl le_rfl (by decide) N hN
    obtain ⟨c,hc⟩ := hw.2 J W hW hf N hN
    subst N
    let x : Fin J.n := ⟨0,by decide⟩
    let y : Fin J.n := ⟨1,by decide⟩
    exact Finset.disjoint_left.mp (by decide : Disjoint (J.A x \ W) (J.A y \ W))
      (hc x (Finset.mem_univ _)) (hc y (Finset.mem_univ _))

private theorem member_bound (I : Instance) (W : Finset ℕ) (N : Finset (Fin I.n)) (i) (hi : i ∈ N) :
    I.A i ∩ W ⊆ I.groupWinners W N :=
  fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩

private theorem union_copy {I J : Instance} {N : Finset (Fin I.n)} {T : Finset (Fin J.n)}
    {W U : Finset ℕ} (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hj : Set.BijOn φ (N : Set (Fin I.n)) (T : Set (Fin J.n)))
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ))
    (hw : W.image σ = U)
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j))) :
    (J.groupWinners U T).card ≤ (I.groupWinners W N).card := by
  refine le_trans ?_ (Finset.card_image_le (f := σ) (s := I.groupWinners W N))
  apply Finset.card_le_card
  intro c hc
  obtain ⟨j,hj',h⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨i,hin,rfl⟩ := hj.surjOn hj'
  rw [← (selected_renaming φ σ hi hw he i hin).1] at h
  exact Finset.image_subset_image (member_bound I W N i hin) h

private theorem fvalid : IsWitnessFunction FPJR wFPJR := by
  classical
  refine ⟨?_,?_,?_⟩
  · exact fun _ _ _ hn => Finset.not_nonempty_empty hn.1
  · intro I W hw
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      rintro N ⟨hn,b,hb,hk,D,hd,hbad⟩
      exact hbad.not_ge (h.2 b hb hk D N hn hd)
    · intro he
      refine ⟨hw,?_⟩
      intro b hb hk D N hn hd
      by_contra! hbad
      have hh : N ∈ wFPJR I W := ⟨hn,b,hb,hk,D,hd,hbad⟩
      rw [he] at hh
      exact hh
  · rintro I J W U N T hsize ⟨hn,b,hb,hk',D,⟨_,ha,ht⟩,hbad⟩ hem
    obtain ⟨hk,_,hU,φ,σ,hj,hi,_,hw,he⟩ := hem
    obtain ⟨B,hB,hm,_,hg⟩ := alternative φ σ hi hw he hU D
    have hct : N.card = T.card := by simpa using hj.ncard_eq
    obtain ⟨i,hin⟩ := hn
    refine ⟨⟨φ i,hj.mapsTo hin⟩,b,hb,hk.symm ▸ hk',B,⟨hB,?_,?_⟩,?_⟩
    · intro j hj'
      obtain ⟨u,hu,rfl⟩ := hj.surjOn hj'
      exact le_trans (ha u hu) (hg u hu)
    · rw [← hct,hsize,hk]
      exact (Nat.mul_le_mul_right _ hm).trans ht
    · exact lt_of_le_of_lt (union_copy φ σ hj hi hw he) hbad

private theorem robust : RobustnessToFullySatisfied FPJR := by
  intro I W hw A' hA hm
  let J := I.withProfile A' hA
  refine ⟨hw.1,?_⟩
  rintro b hb hk D N hn ⟨hd,ha,ht⟩
  by_contra! hbad
  have hh (i) (hi : i ∈ N) : A' i = I.A i := by
    rcases hm i with h|h
    · exact h
    · have hsub : A' i ∩ D ⊆ A' i ∩ W := fun _ hx => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp (h (Finset.mem_inter.mp hx).1)).2⟩
      have hle : b ≤ (A' i ∩ W).card := le_trans (ha i hi) (Finset.card_le_card hsub)
      exact False.elim (hbad.not_ge (hle.trans (Finset.card_le_card (member_bound J W N i hi))))
  have hco : I.IsBetaTCohesive b D N := by
    refine ⟨hd,?_,ht⟩
    intro i hi
    rw [← hh i hi]
    exact ha i hi
  have hs : I.groupWinners W N ⊆ J.groupWinners W N := by
    intro c hc
    obtain ⟨i,hi,hc'⟩ := Finset.mem_biUnion.mp hc
    rw [← hh i hi] at hc'
    exact member_bound J W N i hi hc'
  exact hbad.not_ge ((hw.2 b hb hk D N hn hco).trans (Finset.card_le_card hs))

private theorem individual : IndividualDiscontentment FPJR wFPJR := by
  classical
  refine ⟨fvalid,?_⟩
  rintro I W _ N ⟨hn,b,hb,hk,D,⟨hd,ha,ht⟩,hbad⟩ j hj
  let J := I.copyBallot N j
  have he (i) (hi : i ∈ N) : J.A i = I.A j := by
    simp [J,Instance.copyBallot,Instance.withProfile,hi]
  refine ⟨hn,b,hb,hk,D,⟨hd,?_,ht⟩,?_⟩
  · intro i hi
    change b ≤ (J.A i ∩ D).card
    rw [he i hi]
    exact ha j hj
  · have hs : J.groupWinners W N ⊆ I.groupWinners W N := by
      intro c hc
      obtain ⟨i,hi,ha'⟩ := Finset.mem_biUnion.mp hc
      rw [he i hi] at ha'
      exact member_bound I W N j hj ha'
    exact lt_of_le_of_lt (Finset.card_le_card hs) hbad

private theorem merged : MergeProofness FPJR wFPJR := by
  classical
  refine ⟨fvalid,?_⟩
  rintro I W _ N ⟨hn,b,hb,hk,D,⟨hd,ha,ht⟩,hbad⟩ A' hA _ hm
  let J := I.withProfile A' hA
  refine ⟨hn,b,hb,hk,D,⟨hd,?_,ht⟩,?_⟩
  · intro i hi
    exact (ha i hi).trans (Finset.card_le_card (Finset.inter_subset_inter_right (hm i hi).1))
  · have hs : J.groupWinners W N ⊆ I.groupWinners W N := by
      intro c hc
      obtain ⟨i,hi,ha'⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hb',hw⟩ := Finset.mem_inter.mp ha'
      obtain ⟨j,hj,h'⟩ := Finset.mem_biUnion.mp ((hm i hi).2 hb')
      exact member_bound I W N j hj (Finset.mem_inter.mpr ⟨h',hw⟩)
    exact lt_of_le_of_lt (Finset.card_le_card hs) hbad

private theorem lqf : LowerQuotaExtension FPJR := by
  intro I hp
  have hr : Refines FPJR PJR := by
    intro J W h
    refine ⟨h.1,?_⟩
    intro l hl hk N hn hc
    obtain ⟨D,hD,hcD⟩ := Finset.exists_subset_card_eq (s := J.commonApprovals N) (n := l) hc
    apply h.2 l hl hk D N (large_nonempty J l hl hn)
    refine ⟨fun _ h => (Finset.mem_filter.mp (hD h)).1,?_,?_⟩
    · intro i hi
      have ha : D ⊆ J.A i := fun _ h => (Finset.mem_filter.mp (hD h)).2 i hi
      rw [Finset.inter_eq_right.mpr ha,hcD]
    · rwa [hcD]
  obtain ⟨h1,h2,h3,h4,h5⟩ := proposition_1_party_list_coincide I hp
  apply Set.Subset.antisymm
  · exact (hr I).trans h1.symm.subset
  · exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).subset.trans (core_ref I)

private theorem nonmon : ¬Monotonicity FPJR := by
  classical
  intro h
  let I : Instance := ⟨3,by decide,{0,1,2},fun i => if i.val = 0 then {2} else {0,2},
    fun _ => by split <;> decide,2,by decide,by decide⟩
  let W : Finset ℕ := {0,1}
  let x : Fin I.n := ⟨0,by decide⟩
  have hw : W ∈ FPJR I := by
    refine ⟨⟨by decide,by decide⟩,?_⟩
    rintro b hb hk D N ⟨i,hi⟩ ⟨_,ha,hn⟩
    change b ≤ 2 at hk
    change D.card * 3 ≤ 2 * N.card at hn
    have hl : b ≤ D.card := le_trans (ha i hi) (Finset.card_le_card Finset.inter_subset_right)
    have hcard : N.card ≤ 3 := (Finset.card_le_univ N).trans (Fintype.card_fin _).le
    have hle : b ≤ 1 := by
      by_contra! hgt
      have hu : N = Finset.univ := by
        apply Finset.eq_univ_of_card
        change N.card = Fintype.card (Fin I.n)
        rw [Fintype.card_fin]
        change N.card = 3
        omega
      subst N
      have hx : b ≤ (I.A x).card := le_trans (ha x (Finset.mem_univ _))
        (Finset.card_le_card Finset.inter_subset_left)
      exact hgt.not_ge (hx.trans (by decide : (I.A x).card ≤ 1))
    have hs : ¬ N ⊆ {x} := fun hh => by
      have hq := Finset.card_le_card hh
      rw [Finset.card_singleton] at hq
      omega
    obtain ⟨j,hj,hjx⟩ := Finset.not_subset.mp hs
    have hv : ∀ j : Fin I.n, j ∉ ({x} : Finset _) → 1 ≤ (I.A j ∩ W).card := by decide
    have hwin := hle.trans (hv j hjx)
    exact hwin.trans (Finset.card_le_card (member_bound I W N j hj))
  let A' : Fin I.n → Finset ℕ := fun _ => {0,2}
  let hs : ∀ i, A' i ⊆ I.C := by decide
  let J := I.withProfile A' hs
  have hx := (h I W hw A' hs (by decide)).2 2 (by decide) (by decide) {0,2} Finset.univ
    ⟨x,Finset.mem_univ _⟩ ⟨by decide,by decide,by decide⟩
  exact (by decide : (J.groupWinners W Finset.univ).card < 2).not_ge hx

theorem solution :
    WitnessBased FPJR ∧ IndependenceOfLosers FPJR ∧ RobustnessToFullySatisfied FPJR ∧ LowerQuotaExtension FPJR ∧
      IndividualDiscontentment FPJR wFPJR ∧ MergeProofness FPJR wFPJR ∧
      ¬Monotonicity FPJR ∧ ¬IndependenceOfApprovalSwaps FPJR ∧
      ¬∃ w : WitnessFn, CohesivenessBased FPJR w := by
  have hi := (lemma_9_witness_based_axioms FPJR wFPJR fvalid).1
  exact ⟨⟨wFPJR,fvalid⟩,hi,robust,lqf,individual,merged,nonmon,negatives.1,negatives.2⟩
