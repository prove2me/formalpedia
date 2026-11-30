-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.tongXu_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:10:31.617782+00:00
-- url     : https://prove2.me/submissions/fe612d81-c787-4677-a276-93236acd2fee

import Definitions.hex_3c.hex_9d.Def_WeightedThreeSetPacking_Main_Algorithm
import Theorems.hex_8e.hex_9a.Thm_WeightedThreeSetPacking_Main_core_guarantee

open WeightedThreeSetPacking.Main
open HyperMatchDelay.Batching
open Classical

namespace WRAux

theorem disj_of_matching {E M : Finset (Finset ℕ)} (h : IsMatching E M) {F G : Finset ℕ}
    (hF : F ∈ M) (hG : G ∈ M) (hne : F ≠ G) : Disjoint F G :=
  h.2 (Finset.mem_coe.mpr hF) (Finset.mem_coe.mpr hG) hne

theorem matching_mono {E M M' : Finset (Finset ℕ)} (h : IsMatching E M) (hM : M' ⊆ M) :
    IsMatching E M' :=
  ⟨hM.trans h.1, h.2.subset (by exact_mod_cast hM)⟩

theorem matching_sup {E E' M : Finset (Finset ℕ)} (h : IsMatching E M) (hE : E ⊆ E') :
    IsMatching E' M := ⟨h.1.trans hE, h.2⟩

theorem greedy_foldl {E : Finset (Finset ℕ)} : ∀ (l : List (Finset ℕ)) (M : Finset (Finset ℕ)),
    (∀ e ∈ l, e ∈ E) → IsMatching E M →
    IsMatching E (l.foldl greedyStep M) ∧ M ⊆ l.foldl greedyStep M := by
  intro l
  induction l with
  | nil => intro M _ hM; exact ⟨hM, le_rfl⟩
  | cons e l ih =>
    intro M hl hM
    simp only [List.foldl_cons]
    have hstep : IsMatching E (greedyStep M e) ∧ M ⊆ greedyStep M e := by
      unfold greedyStep
      split_ifs with h
      · refine ⟨⟨Finset.insert_subset (hl e (List.mem_cons_self ..)) hM.1, ?_⟩,
          Finset.subset_insert _ _⟩
        rw [Finset.coe_insert]
        exact hM.2.insert (fun j hj _ => h j hj)
      · exact ⟨hM, le_rfl⟩
    obtain ⟨h1, h2⟩ := ih (greedyStep M e) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hstep.1
    exact ⟨h1, hstep.2.trans h2⟩

theorem hyperGreedy_spec (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    IsMatching E (hyperGreedy E w) ∧ (E.Nonempty → (hyperGreedy E w).Nonempty) := by
  unfold hyperGreedy
  set l := E.toList.mergeSort (fun F H => decide (w H < w F ∨
    (w H = w F ∧ Encodable.encode F ≤ Encodable.encode H))) with hl
  have hlE : ∀ e ∈ l, e ∈ E := by
    intro e he; rw [hl, List.mem_mergeSort, Finset.mem_toList] at he; exact he
  have hemp : IsMatching E (∅ : Finset (Finset ℕ)) := ⟨Finset.empty_subset _, by simp⟩
  refine ⟨(greedy_foldl l ∅ hlE hemp).1, ?_⟩
  intro hne
  obtain ⟨e, he⟩ := hne
  have hel : e ∈ l := by rw [hl, List.mem_mergeSort, Finset.mem_toList]; exact he
  cases hlc : l with
  | nil => rw [hlc] at hel; simp at hel
  | cons x xs =>
    rw [List.foldl_cons]
    have hx : x ∈ E := hlE x (by rw [hlc]; exact List.mem_cons_self ..)
    have h1 : greedyStep ∅ x = {x} := by unfold greedyStep; simp
    rw [h1]
    have := (greedy_foldl xs {x} (fun y hy => hlE y (by rw [hlc]; exact List.mem_cons_of_mem _ hy))
      ⟨by simpa using hx, by simp⟩).2
    exact ⟨x, this (Finset.mem_singleton_self x)⟩

theorem foldl_best {α : Type} (g : α → ℝ) (l : List α) :
    ∀ b : α, (g b ≤ g (l.foldl (fun best X => if g best < g X then X else best) b)) ∧
      (∀ X ∈ l, g X ≤ g (l.foldl (fun best X => if g best < g X then X else best) b)) ∧
      (l.foldl (fun best X => if g best < g X then X else best) b = b ∨
        l.foldl (fun best X => if g best < g X then X else best) b ∈ l) := by
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    set b' := if g b < g x then x else b with hb'
    obtain ⟨h1, h2, h3⟩ := ih b'
    simp only [List.foldl_cons]
    have hbb' : g b ≤ g b' ∧ g x ≤ g b' := by
      rw [hb']; split_ifs with h
      · exact ⟨h.le, le_rfl⟩
      · exact ⟨le_rfl, not_lt.mp h⟩
    refine ⟨le_trans hbb'.1 h1, ?_, ?_⟩
    · intro X hX
      rcases List.mem_cons.mp hX with rfl | hX
      · exact le_trans hbb'.2 h1
      · exact h2 X hX
    · rcases h3 with h3 | h3
      · rw [h3, hb']; split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h3)

/-- Standing hypotheses on a weighted family. -/
structure Good (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Prop where
  sets : ∀ F ∈ E, F.Nonempty ∧ F.card ≤ 3
  pos : ∀ F ∈ E, 0 < w F
  nonneg : ∀ F, 0 ≤ w F

theorem hw_nonneg {w : Finset ℕ → ℝ} (h : ∀ F, 0 ≤ w F) (P : Finset (Finset ℕ)) :
    0 ≤ hyperWeight w P := Finset.sum_nonneg (fun F _ => h F)

theorem residual_sub (E : Finset (Finset ℕ)) (F : Finset ℕ) : residualFamily E F ⊆ E :=
  Finset.filter_subset _ _

theorem mem_residual {E : Finset (Finset ℕ)} {F H : Finset ℕ} :
    H ∈ residualFamily E F ↔ H ∈ E ∧ Disjoint H F := by
  simp [residualFamily]

theorem cand_matching (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (hG : Good E w)
    (F : Finset ℕ) (hF : F ∈ E) : IsMatching E (wrapperCandidate E w F) := by
  unfold wrapperCandidate
  simp only []
  split_ifs with h
  · exact ⟨by simpa using hF, by simp⟩
  · set SF := residualFamily E F
    set lam := (E.card : ℝ) / ((targetRatio - 1) / (E.card : ℝ) * hyperWeight w (hyperGreedy SF w))
    set surv := SF.filter fun H => 0 < ((⌊lam * w H⌋ : ℤ) : ℝ)
    have hsurvE : surv ⊆ E := (Finset.filter_subset _ _).trans (residual_sub E F)
    have hcore := (core_guarantee surv (fun H => ((⌊lam * w H⌋ : ℤ) : ℝ))
      (fun H hH => hG.sets H (hsurvE hH))
      (fun H hH => (Finset.mem_filter.1 hH).2)).1
    set P := twoPhaseCore surv (fun H => ((⌊lam * w H⌋ : ℤ) : ℝ))
    refine ⟨Finset.insert_subset hF (hcore.1.trans hsurvE), ?_⟩
    rw [Finset.coe_insert]
    refine hcore.2.insert (fun G hG' _ => ?_)
    have hGs := hcore.1 (Finset.mem_coe.1 hG')
    have := (mem_residual.1 (Finset.mem_filter.1 hGs).1).2
    exact this.symm

theorem wrapper_spec (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (hG : Good E w) :
    IsMatching E (wrapperPacking E w) ∧
    ∀ F ∈ E, hyperWeight w (wrapperCandidate E w F) ≤ hyperWeight w (wrapperPacking E w) := by
  unfold wrapperPacking
  set l := (E.toList.mergeSort (fun F H => decide (Encodable.encode F ≤ Encodable.encode H))).map
    (wrapperCandidate E w)
  have hmem : ∀ X, X ∈ l ↔ ∃ F ∈ E, wrapperCandidate E w F = X := by
    intro X; simp [l, List.mem_mergeSort]
  obtain ⟨-, h2, h3⟩ := foldl_best (hyperWeight w) l ∅
  have hfold : (fun best P => if hyperWeight w best < hyperWeight w P then P else best) =
      (fun best X => if hyperWeight w best < hyperWeight w X then X else best) := rfl
  refine ⟨?_, fun F hF => h2 _ ((hmem _).2 ⟨F, hF, rfl⟩)⟩
  rcases h3 with h3 | h3
  · rw [h3]; exact ⟨Finset.empty_subset _, by simp⟩
  · obtain ⟨F, hF, hFe⟩ := (hmem _).1 h3
    rw [← hFe]; exact cand_matching E w hG F hF


theorem cand_bound (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (hG : Good E w)
    (O : Finset (Finset ℕ)) (hO : IsMatching E O) (hne : O.Nonempty) :
    ∃ F ∈ E, hyperWeight w O ≤ targetRatio * hyperWeight w (wrapperCandidate E w F) := by
  obtain ⟨Fh, hFhO, hmax⟩ := O.exists_max_image w hne
  have hFhE : Fh ∈ E := hO.1 hFhO
  have hFhpos : 0 < w Fh := hG.pos Fh hFhE
  have hα : targetRatio = 4227 / 2500 := rfl
  set O' := O.erase Fh with hO'def
  have hO'S : O' ⊆ residualFamily E Fh := by
    intro G hG'
    obtain ⟨hne', hGO⟩ := Finset.mem_erase.1 hG'
    exact mem_residual.2 ⟨hO.1 hGO, disj_of_matching hO hGO hFhO hne'⟩
  have hwO : hyperWeight w O = w Fh + hyperWeight w O' := by
    unfold hyperWeight weight; rw [hO'def, Finset.add_sum_erase _ _ hFhO]
  have hO'm : IsMatching (residualFamily E Fh) O' :=
    ⟨hO'S, hO.2.subset (by exact_mod_cast Finset.erase_subset Fh O)⟩
  refine ⟨Fh, hFhE, ?_⟩
  unfold wrapperCandidate
  simp only []
  split_ifs with hS
  · have : O' = ∅ := Finset.subset_empty.1 (hS ▸ hO'S)
    rw [hwO, this]
    simp only [hyperWeight, weight, Finset.sum_empty, Finset.sum_singleton, add_zero]
    rw [hα]; linarith
  · set SF := residualFamily E Fh with hSF
    have hSne : SF.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
    have hSE : SF ⊆ E := residual_sub E Fh
    obtain ⟨hP0m, hP0ne⟩ := hyperGreedy_spec SF w
    set W0 := hyperWeight w (hyperGreedy SF w) with hW0
    have hW0pos : 0 < W0 := by
      unfold W0 hyperWeight weight
      exact Finset.sum_pos (fun H hH => hG.pos H (hSE (hP0m.1 hH))) (hP0ne hSne)
    set n : ℝ := (E.card : ℝ) with hn
    have hn1 : (1 : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Finset.card_pos.2 ⟨Fh, hFhE⟩
    set ζ := (targetRatio - 1) / n with hζ
    have hζpos : 0 < ζ := div_pos (by rw [hα]; norm_num) (by linarith)
    have hζle : ζ ≤ targetRatio - 1 := by
      rw [hζ, div_le_iff₀ (by linarith)]; nlinarith [show (0:ℝ) < targetRatio - 1 by rw [hα]; norm_num]
    have hζn : ζ * n = targetRatio - 1 := by rw [hζ]; field_simp
    set lam := n / (ζ * W0) with hlam
    have hlampos : 0 < lam := div_pos (by linarith) (mul_pos hζpos hW0pos)
    have hlamn : lam * (ζ * W0) = n := by rw [hlam]; field_simp
    set wbar : Finset ℕ → ℝ := fun H => ((⌊lam * w H⌋ : ℤ) : ℝ) with hwbar
    have hwbar0 : ∀ H, 0 ≤ wbar H := fun H => by
      simp only [hwbar]; exact_mod_cast Int.floor_nonneg.2 (mul_nonneg hlampos.le (hG.nonneg H))
    set surv := SF.filter (fun H => 0 < wbar H) with hsurv
    have hsurvE : surv ⊆ E := (Finset.filter_subset _ _).trans hSE
    have hcore := core_guarantee surv wbar (fun H hH => hG.sets H (hsurvE hH))
      (fun H hH => (Finset.mem_filter.1 hH).2)
    set P := twoPhaseCore surv wbar with hP
    -- an optimum packing of SF
    obtain ⟨OF, hOFmem, hOFmax⟩ := (SF.powerset.filter (IsMatching SF)).exists_max_image
      (hyperWeight w) ⟨∅, by simp [IsMatching]⟩
    have hOF : IsMatching SF OF := (Finset.mem_filter.1 hOFmem).2
    have hmemPS : ∀ X, IsMatching SF X → X ∈ SF.powerset.filter (IsMatching SF) :=
      fun X hX => Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hX.1, hX⟩
    have hW0le : W0 ≤ hyperWeight w OF := hOFmax _ (hmemPS _ hP0m)
    have hO'le : hyperWeight w O' ≤ hyperWeight w OF := hOFmax _ (hmemPS _ hO'm)
    set OFs := OF.filter (fun H => 0 < wbar H) with hOFs
    have hOFsm : IsMatching surv OFs := by
      refine ⟨fun H hH => ?_, hOF.2.subset (by exact_mod_cast Finset.filter_subset _ OF)⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hH
      exact Finset.mem_filter.2 ⟨hOF.1 h1, h2⟩
    have hc1 := hcore.2 OFs hOFsm
    have hOFs_eq : hyperWeight wbar OFs = hyperWeight wbar OF := by
      unfold hyperWeight weight
      exact Finset.sum_filter_of_ne (fun H _ hH => lt_of_le_of_ne (hwbar0 H) (Ne.symm hH))
    have hlow : lam * hyperWeight w OF - (OF.card : ℝ) ≤ hyperWeight wbar OF := by
      unfold hyperWeight weight
      have h := Finset.sum_le_sum (s := OF) (f := fun H => lam * w H - 1) (g := wbar)
        (fun H _ => by simp only [hwbar]; exact (Int.sub_one_lt_floor _).le)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
      simpa using h
    have hup : hyperWeight wbar P ≤ lam * hyperWeight w P := by
      unfold hyperWeight weight
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun H _ => by simp only [hwbar]; exact Int.floor_le _)
    have hcardOF : (OF.card : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Finset.card_le_card (hOF.1.trans hSE)
    have h4c : 4 - c = 2 * targetRatio := by rw [hα]; norm_num [c]
    -- lam * W(OF) - n ≤ α lam W(P)
    have hA : lam * hyperWeight w OF - n ≤ targetRatio * (lam * hyperWeight w P) := by
      have hP0 : 0 ≤ targetRatio := by rw [hα]; norm_num
      have := mul_le_mul_of_nonneg_left hup hP0
      rw [h4c, hOFs_eq] at hc1
      linarith
    have hB : hyperWeight w OF - ζ * W0 ≤ targetRatio * hyperWeight w P := by
      have : lam * (hyperWeight w OF - ζ * W0) ≤ lam * (targetRatio * hyperWeight w P) := by
        have : lam * (ζ * W0) = n := hlamn
        nlinarith
      exact le_of_mul_le_mul_left this hlampos
    have hC : (1 - ζ) * hyperWeight w O' ≤ targetRatio * hyperWeight w P := by
      have h1 : 0 ≤ 1 - ζ := by rw [hα] at hζle; linarith
      have h2 := mul_le_mul_of_nonneg_left hO'le h1
      have h3 : ζ * W0 ≤ ζ * hyperWeight w OF := mul_le_mul_of_nonneg_left hW0le hζpos.le
      nlinarith
    have hD : hyperWeight w O' ≤ n * w Fh := by
      unfold hyperWeight weight
      have h1 := Finset.sum_le_card_nsmul O' w (w Fh)
        (fun G hG' => hmax G (Finset.mem_of_mem_erase hG'))
      rw [nsmul_eq_mul] at h1
      have h2 : (O'.card : ℝ) ≤ n := by
        rw [hn]; exact_mod_cast Finset.card_le_card (hO'S.trans hSE)
      nlinarith
    have hE' : ζ * hyperWeight w O' ≤ (targetRatio - 1) * w Fh := by
      rw [← hζn]
      have := mul_le_mul_of_nonneg_left hD hζpos.le
      linarith
    have hFhP : Fh ∉ P := by
      intro hFP
      have hs := hcore.1.1 hFP
      have hd := (mem_residual.1 (Finset.mem_filter.1 hs).1).2
      obtain ⟨x, hx⟩ := (hG.sets Fh hFhE).1
      exact Finset.disjoint_left.1 hd hx hx
    have hins : hyperWeight w (insert Fh P) = w Fh + hyperWeight w P := by
      unfold hyperWeight weight; rw [Finset.sum_insert hFhP]
    rw [hins, hwO]
    nlinarith

end WRAux

namespace WRAux

theorem fold_weight (F : Finset ℕ) : ∀ (l : List InputEdge) (w0 : ℚ),
    (∀ e ∈ l, 0 < e.numerator ∧ 0 < e.denominator) → 0 ≤ w0 →
    0 ≤ l.foldl (fun w e => if e.ground.toFinset = F then
      (e.numerator : ℚ) / e.denominator else w) w0 ∧
    ((∃ e ∈ l, e.ground.toFinset = F) → 0 < l.foldl (fun w e => if e.ground.toFinset = F then
      (e.numerator : ℚ) / e.denominator else w) w0) := by
  intro l
  induction l with
  | nil => intro w0 _ h0; simp [h0]
  | cons x xs ih =>
    intro w0 hv h0
    simp only [List.foldl_cons]
    have hvx := hv x (List.mem_cons_self ..)
    have hxpos : (0 : ℚ) < (x.numerator : ℚ) / x.denominator :=
      div_pos (by exact_mod_cast hvx.1) (by exact_mod_cast hvx.2)
    have hv' : ∀ e ∈ xs, 0 < e.numerator ∧ 0 < e.denominator :=
      fun e he => hv e (List.mem_cons_of_mem _ he)
    split_ifs with hxF
    · obtain ⟨h1, h2⟩ := ih _ hv' hxpos.le
      refine ⟨h1, fun _ => ?_⟩
      -- the fold from a positive start stays positive
      have key : ∀ (l : List InputEdge) (u : ℚ), (∀ e ∈ l, 0 < e.numerator ∧ 0 < e.denominator) →
          0 < u → 0 < l.foldl (fun w e => if e.ground.toFinset = F then
            (e.numerator : ℚ) / e.denominator else w) u := by
        intro l
        induction l with
        | nil => intro u _ hu; simpa using hu
        | cons y ys ihy =>
          intro u hv2 hu
          simp only [List.foldl_cons]
          have hvy := hv2 y (List.mem_cons_self ..)
          apply ihy _ (fun e he => hv2 e (List.mem_cons_of_mem _ he))
          split_ifs
          · exact div_pos (by exact_mod_cast hvy.1) (by exact_mod_cast hvy.2)
          · exact hu
      exact key xs _ hv' hxpos
    · obtain ⟨h1, h2⟩ := ih _ hv' h0
      refine ⟨h1, fun ⟨e, he, heF⟩ => h2 ⟨e, ?_, heF⟩⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd heF hxF
      · exact he

theorem mem_family (I : Input) (F : Finset ℕ) :
    F ∈ I.family ↔ ∃ e ∈ I.entries, e.ground.toFinset = F := by
  simp [Input.family]

theorem input_good (I : Input) : Good I.family I.weight := by
  have hv : ∀ e ∈ I.entries, 0 < e.numerator ∧ 0 < e.denominator :=
    fun e he => ⟨(I.valid e he).2.2.2.1, (I.valid e he).2.2.2.2⟩
  refine ⟨fun F hF => ?_, fun F hF => ?_, fun F => ?_⟩
  · obtain ⟨e, he, rfl⟩ := (mem_family I F).1 hF
    obtain ⟨hnd, h1, h3, -⟩ := I.valid e he
    rw [← Finset.card_pos, List.toFinset_card_of_nodup hnd]
    exact ⟨h1, h3⟩
  · have := (fold_weight F I.entries 0 hv le_rfl).2 ((mem_family I F).1 hF)
    unfold Input.weight Input.rationalWeight
    exact_mod_cast this
  · have := (fold_weight F I.entries 0 hv le_rfl).1
    unfold Input.weight Input.rationalWeight
    exact_mod_cast this

theorem output_eq (I : Input) (h : wrapperPacking I.family I.weight ⊆ I.family) :
    outputFamily (tongXuAlgorithm I) = wrapperPacking I.family I.weight := by
  ext X
  simp only [outputFamily, tongXuAlgorithm, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨l, ⟨e, ⟨he, hW⟩, rfl⟩, rfl⟩; exact hW
  · intro hX
    obtain ⟨e, he, heX⟩ := (mem_family I X).1 (h hX)
    exact ⟨e.ground, ⟨e, ⟨he, heX ▸ hX⟩, rfl⟩, heX⟩

end WRAux

open WRAux in
theorem solution (I : Input) :
    Feasible I (outputFamily (tongXuAlgorithm I)) ∧
    ∀ O, Optimal I O →
      totalWeight I O ≤ (4227/2500 : ℝ) * totalWeight I (outputFamily (tongXuAlgorithm I)) := by
  have hG := input_good I
  obtain ⟨hm, hbest⟩ := wrapper_spec I.family I.weight hG
  rw [output_eq I hm.1]
  refine ⟨hm, fun O hO => ?_⟩
  have hOm : IsMatching I.family O := hO.1
  show hyperWeight I.weight O ≤ (4227/2500 : ℝ) * hyperWeight I.weight (wrapperPacking I.family I.weight)
  rcases O.eq_empty_or_nonempty with rfl | hne
  · have := hw_nonneg hG.nonneg (wrapperPacking I.family I.weight)
    have h0 : hyperWeight I.weight (∅ : Finset (Finset ℕ)) = 0 := by simp [hyperWeight, weight]
    rw [h0]; positivity
  · obtain ⟨F, hF, hle⟩ := cand_bound I.family I.weight hG O hOm hne
    have := hbest F hF
    have hα : targetRatio = 4227 / 2500 := rfl
    rw [hα] at hle
    nlinarith
