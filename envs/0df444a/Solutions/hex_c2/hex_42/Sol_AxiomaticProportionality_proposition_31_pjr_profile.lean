-- Prove2me | solution 1 for AxiomaticProportionality.proposition_31_pjr_profile
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T14:06:14.323422+00:00
-- url     : https://prove2.me/submissions/e4111834-d77a-47b2-b0be-5ddfe2bd3691

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses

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

private theorem common_copy {I J : Instance} {N : Finset (Fin I.n)} {T : Finset (Fin J.n)} {W : Finset ℕ}
    (φ : Fin I.n → Fin J.n) (σ : ℕ → ℕ)
    (hj : Set.BijOn φ (N : Set (Fin I.n)) (T : Set (Fin J.n)))
    (hi : Set.InjOn σ (I.relevant W N : Set ℕ))
    (he : ∀ j ∈ N, ∀ c ∈ I.relevant W N, (c ∈ I.A j ↔ σ c ∈ J.A (φ j)))
    (hn : N.Nonempty) :
    (I.commonApprovals N).card ≤ (J.commonApprovals T).card := by
  obtain ⟨i,hi'⟩ := hn
  have ha (c) (hc : c ∈ I.commonApprovals N) := (Finset.mem_filter.mp hc).2
  have hsub : I.commonApprovals N ⊆ I.relevant W N := by
    intro c hc
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi',ha c hc i hi'⟩)
  rw [← Finset.card_image_of_injOn (hi.mono (show (I.commonApprovals N : Set ℕ) ⊆ I.relevant W N from hsub))]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hx
  have hb (j) (hj' : j ∈ N) := (he j hj' a (hsub ha')).mp (ha a ha' j hj')
  refine Finset.mem_filter.mpr ⟨J.A_subset _ (hb i hi'), ?_⟩
  intro j hj'
  obtain ⟨k,hk,rfl⟩ := hj.surjOn hj'
  exact hb k hk

private theorem preserve_common (I : Instance) (N : Finset (Fin I.n)) (l : ℕ)
    (hc : I.IsCohesive l N) (A' : Fin I.n → Finset ℕ) (hA : ∀ i, A' i ⊆ I.C)
    (h : ∀ c ∈ I.commonApprovals N, ∀ i ∈ N, c ∈ A' i) :
    (I.withProfile A' hA).IsCohesive l N := by
  apply le_trans hc
  apply Finset.card_le_card
  intro c h'
  change c ∈ I.C.filter (fun a => ∀ i ∈ N, a ∈ A' i)
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h').1, h c h'⟩

private theorem has_loser (I : Instance) (W : Finset ℕ) (N : Finset (Fin I.n)) (l : ℕ)
    (hc : I.IsCohesive l N) (j : Fin I.n) (hj : j ∈ N) (hb : (I.A j ∩ W).card < l) :
    ∃ c, ∀ i ∈ N, c ∈ I.A i \ W := by
  obtain ⟨c,ha,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le hb hc)
  have h := (Finset.mem_filter.mp ha).2
  exact ⟨c, fun i hi => Finset.mem_sdiff.mpr ⟨h i hi, fun hw => hn (Finset.mem_inter.mpr ⟨h j hj,hw⟩)⟩⟩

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

private theorem valid : IsWitnessFunction PJR wPJR := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro I W _ ⟨l,hl,_,hn,_⟩
    exact Finset.not_nonempty_empty (large_nonempty I l hl hn)
  · intro I W hw
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      rintro N ⟨l,hl,hk,hn,hc,hb⟩
      exact hb.not_ge (h.2 l hl hk N hn hc)
    · intro he
      refine ⟨hw,?_⟩
      intro l hl hk N hn hc
      by_contra! hb
      have hm : N ∈ wPJR I W := ⟨l,hl,hk,hn,hc,hb⟩
      rw [he] at hm
      exact hm
  · rintro I J W U N T hsize ⟨l,hl,hlk,hn,hc,hb⟩ emb
    obtain ⟨hk, _, _, φ, σ, hj, hi, _, hw, he⟩ := emb
    have hct : N.card = T.card := by simpa using hj.ncard_eq
    refine ⟨l,hl,hk.symm ▸ hlk,?_,?_,?_⟩
    · unfold Instance.IsLarge
      rwa [← hct,hsize,hk]
    · exact le_trans hc (common_copy φ σ hj hi he (large_nonempty I l hl hn))
    · exact lt_of_le_of_lt (union_copy φ σ hj hi hw he) hb

theorem solution :
    WitnessBased PJR ∧ IndependenceOfLosers PJR ∧ RobustnessToFullySatisfied PJR ∧ LowerQuotaExtension PJR ∧
      CohesivenessBased PJR wPJR ∧ IndividualDiscontentment PJR wPJR ∧
      MergeProofness PJR wPJR ∧ ¬Monotonicity PJR ∧ ¬IndependenceOfApprovalSwaps PJR := by
  classical
  have hcoh : CohesivenessBased PJR wPJR := by
    refine ⟨valid,?_⟩
    rintro I W _ _ N ⟨l,hl,hk,hn,hc,hb⟩
    obtain ⟨j,hj⟩ := large_nonempty I l hl hn
    exact has_loser I W N l hc j hj (lt_of_le_of_lt (Finset.card_le_card (member_bound I W N j hj)) hb)
  have h := lemma_9_witness_based_axioms PJR wPJR valid
  refine ⟨⟨wPJR, valid⟩,h.1,h.2 hcoh,?_,hcoh,⟨valid,?_⟩,⟨valid,?_⟩,?_,?_⟩
  · intro I hp
    obtain ⟨h1,h2,h3,_⟩ := proposition_1_party_list_coincide I hp
    exact h1.symm
  · rintro I W _ N ⟨l,hl,hk,hn,hc,hb⟩ j hj
    let J := I.copyBallot N j
    have he (i) (hi : i ∈ N) : J.A i = I.A j := by
      simp [J,Instance.copyBallot,Instance.withProfile,hi]
    refine ⟨l,hl,hk,hn,?_,?_⟩
    · apply preserve_common I N l hc
      intro c ha i hi
      change c ∈ J.A i
      rw [he i hi]
      exact (Finset.mem_filter.mp ha).2 j hj
    · have hsub : J.groupWinners W N ⊆ I.groupWinners W N := by
        intro c ha
        obtain ⟨i,hi,ha'⟩ := Finset.mem_biUnion.mp ha
        rw [he i hi] at ha'
        exact member_bound I W N j hj ha'
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hb
  · rintro I W _ N ⟨l,hl,hk,hn,hc,hb⟩ A' hA _ hm
    let J := I.withProfile A' hA
    refine ⟨l,hl,hk,hn,?_,?_⟩
    · apply preserve_common I N l hc
      exact fun c ha i hi => (hm i hi).1 ((Finset.mem_filter.mp ha).2 i hi)
    · have hsub : J.groupWinners W N ⊆ I.groupWinners W N := by
        intro c ha
        obtain ⟨i,hi,ha'⟩ := Finset.mem_biUnion.mp ha
        obtain ⟨hb',hw⟩ := Finset.mem_inter.mp ha'
        obtain ⟨j,hj,h'⟩ := Finset.mem_biUnion.mp ((hm i hi).2 hb')
        exact member_bound I W N j hj (Finset.mem_inter.mpr ⟨h',hw⟩)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hb
  · intro h
    let I : Instance := ⟨3,by decide,{0,1,2},fun i => if i.val = 0 then {2} else {0,2},
      fun _ => by split <;> decide, 2,by decide,by decide⟩
    let W : Finset ℕ := {0,1}
    let x : Fin I.n := ⟨0,by decide⟩
    have hw : W ∈ PJR I := by
      refine ⟨⟨by decide,by decide⟩,?_⟩
      intro l hl hk N hn hc
      change l ≤ 2 at hk
      change l * 3 ≤ 2 * N.card at hn
      by_cases h2 : l = 2
      · have hu : N = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hcard := Finset.card_le_univ N
          rw [Fintype.card_fin] at hcard ⊢
          change N.card ≤ 3 at hcard
          change N.card = 3
          omega
        subst N l
        exact False.elim ((by unfold Instance.IsCohesive; decide : ¬I.IsCohesive 2 Finset.univ) hc)
      · have hs : ¬ N ⊆ {x} := fun hh => by
          have hq := Finset.card_le_card hh
          rw [Finset.card_singleton] at hq
          omega
        obtain ⟨j,hj,hjx⟩ := Finset.not_subset.mp hs
        have ha : ∀ j : Fin I.n, j ∉ ({x} : Finset _) → 1 ≤ (I.A j ∩ W).card := by decide
        have hle := le_trans (by omega : l ≤ 1) (ha j hjx)
        exact hle.trans (Finset.card_le_card (member_bound I W N j hj))
    let A' : Fin I.n → Finset ℕ := fun _ => {0,2}
    let hs : ∀ i, A' i ⊆ I.C := by decide
    let J := I.withProfile A' hs
    have hx := (h I W hw A' hs (by decide)).2 2 (by decide) (by decide) Finset.univ
      (by unfold Instance.IsLarge; decide) (by unfold Instance.IsCohesive; decide)
    exact (by decide : (J.groupWinners W Finset.univ).card < 2).not_ge hx
  · intro h
    let I : Instance := ⟨3,by decide,{0,1,2},fun i => if i.val = 0 then {1,2} else {0,2},
      fun _ => by split <;> decide, 2,by decide,by decide⟩
    let W : Finset ℕ := {0,1}
    let x : Fin I.n := ⟨0,by decide⟩
    have hw : W ∈ PJR I := by
      refine ⟨⟨by decide,by decide⟩,?_⟩
      intro l hl hk N hn hc
      change l ≤ 2 at hk
      change l * 3 ≤ 2 * N.card at hn
      by_cases h2 : l = 2
      · have hu : N = Finset.univ := by
          apply Finset.eq_univ_of_card
          have hcard := Finset.card_le_univ N
          rw [Fintype.card_fin] at hcard ⊢
          change N.card ≤ 3 at hcard
          change N.card = 3
          omega
        subst N l
        exact False.elim ((by unfold Instance.IsCohesive; decide : ¬I.IsCohesive 2 Finset.univ) hc)
      · have hs : ¬ N ⊆ {x} := fun hh => by
          have hq := Finset.card_le_card hh
          rw [Finset.card_singleton] at hq
          omega
        obtain ⟨j,hj,hjx⟩ := Finset.not_subset.mp hs
        have ha : ∀ j : Fin I.n, j ∉ ({x} : Finset _) → 1 ≤ (I.A j ∩ W).card := by decide
        have hle := le_trans (by omega : l ≤ 1) (ha j hjx)
        exact hle.trans (Finset.card_le_card (member_bound I W N j hj))
    let A' : Fin I.n → Finset ℕ := fun _ => {0,2}
    let hs : ∀ i, A' i ⊆ I.C := by decide
    let J := I.withProfile A' hs
    have hx := (h I W hw A' hs (by decide)).2 2 (by decide) (by decide) Finset.univ
      (by unfold Instance.IsLarge; decide) (by unfold Instance.IsCohesive; decide)
    exact (by decide : (J.groupWinners W Finset.univ).card < 2).not_ge hx
