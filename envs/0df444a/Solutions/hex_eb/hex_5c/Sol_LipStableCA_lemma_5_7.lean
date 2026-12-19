-- Prove2me | solution 1 for LipStableCA.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:57.851102+00:00
-- url     : https://prove2.me/submissions/48cabcb1-cfef-4dfc-815a-4b201490ec6f

import Definitions.hex_d2.hex_31.Def_LipStableCA_randomBlock

open LipStableCA

open ComplementFreeCA.CFRounding

private theorem first_spec {α : Type*} (ord : LinearOrder α) (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : firstMaximizerOn ord s hs f ∈ s ∧
    (∀ b ∈ s, f b ≤ f (firstMaximizerOn ord s hs f)) ∧
    (∀ b ∈ s, (∀ c ∈ s, f c ≤ f b) → ord.le (firstMaximizerOn ord s hs f) b) := by
  classical
  letI := ord
  let D := s.filter fun a => ∀ b ∈ s, f b ≤ f a
  have hd : D.Nonempty := by
    obtain ⟨a,ha,hh⟩ := Finset.exists_max_image s f hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
  have hx := Finset.mem_filter.mp (D.min'_mem hd)
  refine ⟨hx.1,hx.2,?_⟩
  intro b hb hh
  exact D.min'_le b (Finset.mem_filter.mpr ⟨hb,hh⟩)

private theorem winner_spec {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v : Fin n → ℝ) :
    winnerSet ord Q J τ z v ∈ feasibleFamily Q J ∧
    ∀ I ∈ feasibleFamily Q J, weightedValue τ z v I ≤ weightedValue τ z v (winnerSet ord Q J τ z v) := by
  have h := first_spec ord (feasibleFamily Q J) ⟨∅,empty_mem_feasibleFamily Q J⟩ (weightedValue τ z v)
  exact ⟨h.1,h.2.1⟩

private theorem feasible_erase {n m : ℕ} {Q : Fin n → Finset (Fin m)} {J I : Finset (Fin n)}
    (hI : I ∈ feasibleFamily Q J) (i : Fin n) : I.erase i ∈ feasibleFamily Q J := by
  classical
  obtain ⟨hsub,hd⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans
    (Finset.mem_powerset.mp hsub)), fun a ha b hb => hd a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩

private noncomputable def noBid {n m : ℕ} (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    (τ : ℝ) (z v : Fin n → ℝ) (i : Fin n) :=
  ((feasibleFamily Q J).filter fun I => i ∉ I).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleFamily Q J, by simp⟩⟩ (weightedValue τ z v)

private theorem scal_identity {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v w : Fin n → ℝ) (i : Fin n)
    (he : ∀ j, j ≠ i → w j = v j) :
    Real.exp (τ*z i) * ((if i ∈ winnerSet ord Q J τ z w then v i else 0) - scalarPay ord Q J τ z w i) =
      weightedValue τ z v (winnerSet ord Q J τ z w) - noBid Q J τ z v i := by
  have hx : ∀ I : Finset (Fin n), i ∉ I → weightedValue τ z w I = weightedValue τ z v I := by
    intro I hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by rintro rfl; contradiction)]
  have hnb : noBid Q J τ z w i = noBid Q J τ z v i := by
    unfold noBid
    apply Finset.sup'_congr _ rfl
    exact fun I hI => hx _ (Finset.mem_filter.mp hI).2
  let I := winnerSet ord Q J τ z w
  have hw := winner_spec ord Q J τ z w
  by_cases hi : i ∈ I
  · have hu : weightedValue τ z v I = Real.exp (τ*z i)*v i + weightedValue τ z v (I.erase i) :=
      (Finset.add_sum_erase I (fun j => Real.exp (τ*z j) * v j) hi).symm
    change Real.exp (τ*z i) * ((if i ∈ I then v i else 0) - _) = weightedValue τ z v I - _
    rw [if_pos hi, scalarPay, if_pos hi]
    change _ * (v i - _ * (noBid Q J τ z w i - weightedValue τ z w (I.erase i))) = _
    rw [hnb,hx _ (Finset.notMem_erase _ _),hu,mul_sub,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    ring
  · have ho : noBid Q J τ z w i = weightedValue τ z w I := by
      apply le_antisymm
      · apply Finset.sup'_le
        exact fun J hJ => hw.2 J (Finset.mem_filter.mp hJ).1
      · exact Finset.le_sup' (f := weightedValue τ z w) (Finset.mem_filter.mpr ⟨hw.1,hi⟩)
    rw [scalarPay,if_neg hi,if_neg hi,← hnb,ho,hx I hi]
    simp [I]

private theorem lemma_3_2 {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (z : Fin n → ℝ) :
    ScalarTruthful (fun v => winnerSet ord Q J (tauOf ϵ) z v) (fun v => scalarPay ord Q J (tauOf ϵ) z v) ∧
    ∀ v : Fin n → ℝ, (∀ h, 0 ≤ v h) → ∀ i,
      0 ≤ (if i ∈ winnerSet ord Q J (tauOf ϵ) z v then v i else 0) - scalarPay ord Q J (tauOf ϵ) z v i ∧
        0 ≤ scalarPay ord Q J (tauOf ϵ) z v i := by
  let τ := tauOf ϵ
  constructor
  · intro i v x _ _
    apply le_of_mul_le_mul_left _ (Real.exp_pos (τ*z i))
    rw [scal_identity ord Q J τ z v (Function.update v i x) i (by intro j hj; simp [hj]),
      scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
    apply sub_le_sub
    · exact (winner_spec ord Q J τ z v).2 _ (winner_spec ord Q J τ z (Function.update v i x)).1
    · exact le_rfl
  · intro v _ i
    have hw := winner_spec ord Q J τ z v
    constructor
    · apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (τ*z i))
      rw [scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
      apply sub_nonneg.mpr
      apply Finset.sup'_le
      exact fun I hI => hw.2 _ (Finset.mem_filter.mp hI).1
    · unfold scalarPay
      split
      · apply mul_nonneg (by positivity)
        apply sub_nonneg.mpr
        exact Finset.le_sup' (f := weightedValue τ z v) (Finset.mem_filter.mpr
          ⟨feasible_erase hw.1 i, Finset.notMem_erase _ _⟩)
      · exact le_rfl

open MeasureTheory

private theorem measurable_cases {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Finite A] [MeasurableSingletonClass A] {S : Ω → A} (hs : Measurable S) (f : Ω → A → B)
    (hf : ∀ a, Measurable (fun ω => f ω a)) : Measurable (fun ω => f ω (S ω)) := by
  intro U hU
  have he : (fun ω => f ω (S ω)) ⁻¹' U = ⋃ a, S ⁻¹' {a} ∩ (fun ω => f ω a) ⁻¹' U := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hs (measurableSet_singleton a)).inter (hf a hU)

private theorem meas_first {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Finite A]
    (ord : LinearOrder A) (s : Finset A) (hs : s.Nonempty) (f : Ω → A → ℝ)
    (hf : ∀ a, Measurable fun ω => f ω a) : Measurable fun ω => firstMaximizerOn ord s hs (f ω) := by
  classical
  letI := ord
  let w := fun ω => firstMaximizerOn ord s hs (f ω)
  have hw := fun ω => first_spec ord s hs (f ω)
  apply measurable_to_countable
  intro y
  have he : w ⁻¹' {w y} = ⋂ b : ↥s, {ω | f ω b ≤ f ω (w y)} ∩
      {ω | b.val < w y → f ω b < f ω (w y)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h b
      rw [← h]
      refine ⟨(hw ω).2.1 _ b.property,?_⟩
      intro hb
      by_contra! hge
      exact (not_le.mpr hb) ((hw ω).2.2 _ b.property (fun c hc => ((hw ω).2.1 c hc).trans hge))
    · intro h
      have hle : w ω ≤ w y := (hw ω).2.2 _ (hw y).1 (fun c hc => (h ⟨c,hc⟩).1)
      apply le_antisymm hle
      by_contra! hlt
      exact not_lt_of_ge ((hw ω).2.1 _ (hw y).1) ((h ⟨w ω,(hw ω).1⟩).2 hlt)
  change MeasurableSet (w ⁻¹' {w y})
  rw [he]
  apply MeasurableSet.iInter; intro b
  apply (measurableSet_le (hf b.val) (hf (w y))).inter
  by_cases h : b.val < w y
  · simp only [h,true_implies]
    exact measurableSet_lt (hf b.val) (hf (w y))
  · simp [h]

private theorem measurable_weighted {n : ℕ} (τ : ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) :
    Measurable (fun z => weightedValue τ z v I) := by
  unfold weightedValue
  fun_prop

private theorem measurable_winner {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (v : Fin n → ℝ) :
    Measurable (fun z => winnerSet ord Q J τ z v) :=
  meas_first ord _ _ (fun z => weightedValue τ z v) (measurable_weighted τ v)

private theorem measurable_scalarpay {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    Measurable (fun z => scalarPay ord Q J τ z v i) := by
  let F := (feasibleFamily Q J).filter fun I => i ∉ I
  have hF : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleFamily Q J,by simp⟩⟩
  have hsup : Measurable (fun z => F.sup' hF (weightedValue τ z v)) := by
    have h := F.measurable_sup' hF (f := fun I z => weightedValue τ z v I)
      (fun I _ => measurable_weighted τ v I)
    convert h using 1
    funext z
    simp only [Finset.sup'_apply]
  unfold scalarPay
  let f := fun (z : Fin n → ℝ) (I : Finset (Fin n)) => if i ∈ I then
    (Real.exp (τ * z i))⁻¹ * (F.sup' hF (weightedValue τ z v) - weightedValue τ z v (I.erase i)) else 0
  apply measurable_cases (measurable_winner ord Q J τ v) f
  intro I
  by_cases h : i ∈ I
  · simp only [f, if_pos h]
    exact Measurable.mul (by fun_prop) (hsup.sub (measurable_weighted τ v _))
  · simp only [f, if_neg h]; exact measurable_const

private theorem rb_rule {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (ω : BlockSeed n m) (i : Fin n) :
    ((randomBlock ord).alloc v ω).1 i =
      if (blockOffer ω i).Nonempty ∧ i ∈ blockWinners ord v ω i then blockOffer ω i else ∅ := by
  classical
  let A := fun h => if (blockOffer ω h).Nonempty ∧ h ∈ blockWinners ord v ω h then blockOffer ω h else ∅
  have ha : IsAllocation A := by
    intro a b hab
    unfold A
    split_ifs
    · next hx hy =>
        by_cases he : bidderBlock ω a = bidderBlock ω b
        · have hwin : blockWinners ord v ω a = blockWinners ord v ω b := by
            simp only [blockWinners, blockParticipants, blockOffer, he]
          have h := (winner_spec ord (fun _ => blockOffer ω a) (blockParticipants ω a)
            (tauOf (1/2)) ω.2.2 (fun j => v j (blockOffer ω a))).1
          have hdis := (Finset.mem_filter.mp h).2 a hx.2 b (by change b ∈ blockWinners ord v ω a; rw [hwin]; exact hy.2) hab
          have hq : blockOffer ω b = blockOffer ω a := by simp only [blockOffer,he]
          rw [hq]
          exact hdis
        · apply Finset.disjoint_left.mpr
          intro j hj hj'
          exact he ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2)
    all_goals simp
  change (toAlloc A).1 i = A i
  have he : toAlloc A = ⟨A,ha⟩ := by
    change (if h : IsAllocation A then (⟨A,h⟩ : Alloc n m) else Alloc.empty n m) = _
    exact dif_pos ha
  rw [he]

theorem solution {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) :
    (randomBlock ord : Mechanism n m (BlockSeed n m)).Measurable ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).PayMeasurable ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).IsUT (blockMeasure n m) ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).IsExPostIR (blockMeasure n m) := by
  let D := Fin (blockLevel m+1) × ((Fin m → Fin (2^blockLevel m)) × (Fin n → Fin (2^blockLevel m)))
  let d := fun ω : BlockSeed n m => (ω.1,ω.2.1)
  have hd : Measurable d := by unfold d; fun_prop
  let repl := fun (ω : BlockSeed n m) (a : D) => ((a.1,a.2,ω.2.2) : BlockSeed n m)
  have hv0 : ∀ (v : Profile n m), IsProfile v → ∀ j B, 0 ≤ v j B := by
    intro v hv j B
    have h := (hv j).2 ∅ B (Finset.empty_subset _)
    rwa [(hv j).1] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _
    apply measurable_cases hd (fun ω a => (randomBlock ord).alloc v (repl ω a))
    intro a
    apply (measurable_of_finite (toAlloc (n := n) (m := m))).comp
    apply measurable_pi_lambda; intro i
    let w : BlockSeed n m := (a.1,a.2,fun _ => 0)
    have hw := measurable_winner ord (fun _ => blockOffer w i) (blockParticipants w i)
        (tauOf (1/2)) (fun j => v j (blockOffer w i))
    let f := fun I : Finset (Fin n) => if (blockOffer w i).Nonempty ∧ i ∈ I then blockOffer w i else ∅
    have hz : Measurable (fun ω : BlockSeed n m => ω.2.2) := by fun_prop
    exact (measurable_of_finite f).comp (hw.comp hz)
  · intro v _ i
    apply measurable_cases hd (fun ω a => (randomBlock ord).pay v (repl ω a) i)
    intro a
    let w : BlockSeed n m := (a.1,a.2,fun _ => 0)
    change Measurable (fun ω : BlockSeed n m => if (blockOffer w i).Nonempty then
      scalarPay ord (fun _ => blockOffer w i) (blockParticipants w i) (tauOf (1/2)) ω.2.2
        (fun j => v j (blockOffer w i)) i else 0)
    by_cases h : (blockOffer w i).Nonempty
    · simp only [if_pos h]
      exact (measurable_scalarpay _ _ _ _ _ _).comp (measurable_snd.comp measurable_snd)
    · simp [h]
  · apply Filter.Eventually.of_forall
    intro ω i v u hv hu
    rw [rb_rule,rb_rule]
    by_cases h : (blockOffer ω i).Nonempty
    · let V := fun j => v j (blockOffer ω i)
      have he : (fun j => Function.update v i u j (blockOffer ω i)) =
          Function.update V i (u (blockOffer ω i)) := by
        funext j; by_cases hj : j = i <;> simp [hj,V]
      have hn := hu.2 ∅ (blockOffer ω i) (Finset.empty_subset _)
      rw [hu.1] at hn
      have ht := (lemma_3_2 ord (fun _ => blockOffer ω i) (blockParticipants ω i)
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num) ω.2.2).1 i V _ (fun j => hv0 v hv j _) hn
      simp only [randomBlock,blockWinners,h, true_and, if_pos, he, apply_ite (v i), show v i ∅ = 0 from (hv i).1]
      exact ht
    · simp [randomBlock,h]
  · intro v hv i
    apply Filter.Eventually.of_forall
    intro ω
    rw [rb_rule]
    by_cases h : (blockOffer ω i).Nonempty
    · have ht := (lemma_3_2 ord (fun _ => blockOffer ω i) (blockParticipants ω i)
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num) ω.2.2).2
          (fun j => v j (blockOffer ω i)) (fun j => hv0 v hv j _) i
      simp only [randomBlock,blockWinners,h, true_and, if_pos, apply_ite (v i), show v i ∅ = 0 from (hv i).1]
      exact ht.1
    · simp [randomBlock,h,show v i ∅ = 0 from (hv i).1]
