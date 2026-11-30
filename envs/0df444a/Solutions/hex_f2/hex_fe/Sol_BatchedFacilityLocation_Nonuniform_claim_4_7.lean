-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.claim_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:17.675139+00:00
-- url     : https://prove2.me/submissions/03e2bcd1-8546-4df5-863c-39d4ec9cf613

import Mathlib
import Definitions.hex_ef.hex_f8.Def_BatchedFacilityLocation_Nonuniform_Certificates
import Definitions.hex_fb.hex_9c.Def_BFL_Run
open MeasureTheory
open scoped ENNReal
namespace BatchedFacilityLocation.Nonuniform.E47
open BatchedFacilityLocation.Nonuniform BatchedFacilityLocation.Nonuniform.Lib
noncomputable section
open Classical
variable {S : Type*} [Fintype S] [MetricSpace S]
def Gw (c : S) (F : Finset S) (x : S) (M : Finset S) : ℝ≥0∞ :=
  min (dset c F - ENNReal.ofReal (dist c x)) (dset x M)
def termw (f : S → ℝ) (c : S) (F : Finset S) (x : S) (t : Lev f) : ℝ≥0∞ :=
  min (ENNReal.ofReal (t : ℝ)) (Gw c F x (MsetLt f t) - Gw c F x (Mset f t))
theorem Gw_anti (c : S) (F : Finset S) (x : S) {M M' : Finset S} (h : M ⊆ M') :
    Gw c F x M' ≤ Gw c F x M :=
  min_le_min le_rfl (dset_anti x h)
theorem Gw_ne_top (f : S → ℝ) (c : S) (F : Finset S) (x : S) (t : Lev f) :
    Gw c F x (Mset f t) ≠ ⊤ :=
  ne_top_of_le_ne_top (dset_Mset_ne_top f x t) (min_le_right _ _)
theorem diff_eq (A d1 d2 : ℝ≥0∞) (h : d2 ≤ d1) : min d1 A - d2 = min A d1 - min A d2 := by
  rcases le_total A d2 with hA | hA
  · rw [min_eq_right (hA.trans h), min_eq_left hA, min_eq_left (hA.trans h),
      tsub_eq_zero_of_le hA, tsub_self]
  · rw [min_eq_right hA, min_comm]
theorem mul_min_div (a X : ℝ≥0∞) (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    a * min 1 (X / a) = min a X := by
  rw [mul_min, mul_one, ENNReal.mul_div_cancel ha0 hat]
theorem lintegral_Ystep (f : S → ℝ) (hf : ∀ y, 0 < f y) (c : S) (F : Finset S) (x : S) :
    ∫⁻ u, Ystep f c F x u ∂(stepLaw f) =
      ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c), termw f c F x t := by
  unfold Ystep
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [lintegral_const_mul _ (Measurable.ite (measurableSet_certStep f c F x t)
      measurable_const measurable_const), lintegral_certStep f hf]
    have ht := lev_pos f t
    rw [mul_min_div _ _ (by simpa using ht) ENNReal.ofReal_ne_top, termw, Gw, Gw,
      diff_eq _ _ _ (dset_anti x (MsetLt_subset_Mset f t))]
  · intro t _
    exact (Measurable.ite (measurableSet_certStep f c F x t) measurable_const
      measurable_const).const_mul _
theorem tele (f : S → ℝ) (G : Finset S → ℝ≥0∞) (hG : ∀ M M', M ⊆ M' → G M' ≤ G M)
    (a : ℝ) (b : ℝ) :
    ∑ t ∈ Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b),
      (G (MsetLt f t) - G (Mset f t)) = G (Mset f a) - G (Mset f b) := by
  suffices H : ∀ L : Finset (Lev f), ∀ b : ℝ,
      L = Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b) →
      ∑ t ∈ L, (G (MsetLt f t) - G (Mset f t)) = G (Mset f a) - G (Mset f b) from
    H _ b rfl
  intro L
  induction L using Finset.induction_on_max with
  | empty =>
    intro b hL
    rw [Finset.sum_empty]
    rcases le_or_gt a b with hab | hab
    · have : Mset f a = Mset f b := by
        ext y
        simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact h.trans hab
        · intro h
          by_contra h'
          push Not at h'
          have hm : (⟨fhat f y, fhat_mem_levels f y⟩ : Lev f) ∈
              Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b) := by
            simp [h', h]
          rw [← hL] at hm
          simp at hm
      rw [this, tsub_self]
    · exact (tsub_eq_zero_of_le (hG _ _ (Mset_mono f hab.le))).symm
  | insert t L' hlt IH =>
    intro b hL
    have htmem : t ∈ Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b) := by
      rw [← hL]; exact Finset.mem_insert_self _ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htmem
    have hnot : t ∉ L' := fun h => lt_irrefl _ (hlt t h)
    have memL : ∀ s : Lev f, a < (s : ℝ) → (s : ℝ) ≤ b → s ≠ t → s ∈ L' := by
      intro s h1 h2 h3
      have : s ∈ insert t L' := by rw [hL]; simp [h1, h2]
      rcases Finset.mem_insert.1 this with h | h
      · exact absurd h h3
      · exact h
    have memL' : ∀ s ∈ L', a < (s : ℝ) ∧ (s : ℝ) ≤ b := by
      intro s hs
      have : s ∈ insert t L' := Finset.mem_insert_of_mem hs
      rw [hL] at this; simpa using this
    set b' : ℝ := if h : L'.Nonempty then ((L'.max' h : Lev f) : ℝ) else a with hb'
    have hab' : a ≤ b' := by
      rw [hb']; split_ifs with h
      · exact (memL' _ (L'.max'_mem h)).1.le
      · exact le_rfl
    have hb't : b' < t := by
      rw [hb']; split_ifs with h
      · exact hlt _ (L'.max'_mem h)
      · exact htmem.1
    have hL' : L' = Finset.univ.filter (fun t : Lev f => a < (t : ℝ) ∧ (t : ℝ) ≤ b') := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hs
        refine ⟨(memL' s hs).1, ?_⟩
        rw [hb', dif_pos ⟨s, hs⟩]
        exact L'.le_max' s hs
      · intro ⟨h1, h2⟩
        exact memL s h1 (h2.trans (hb't.le.trans htmem.2)) (fun h => by
          subst h; exact lt_irrefl _ (lt_of_le_of_lt h2 hb't))
    have hLt : MsetLt f t = Mset f b' := by
      ext y
      simp only [MsetLt, Mset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        by_cases hya : fhat f y ≤ a
        · exact hya.trans hab'
        · push Not at hya
          have hs := memL ⟨fhat f y, fhat_mem_levels f y⟩ hya (hy.le.trans htmem.2)
            (fun h => by
              have : fhat f y = (t : ℝ) := congrArg Subtype.val h
              exact lt_irrefl _ (this ▸ hy))
          rw [hb', dif_pos ⟨_, hs⟩]
          exact L'.le_max' _ hs
      · intro hy; exact lt_of_le_of_lt hy hb't
    have hbt : Mset f b = Mset f t := by
      ext y
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        by_cases hya : fhat f y ≤ a
        · exact hya.trans htmem.1.le
        · push Not at hya
          by_cases hyt : (⟨fhat f y, fhat_mem_levels f y⟩ : Lev f) = t
          · exact (congrArg Subtype.val hyt).le
          · exact (hlt _ (memL _ hya hy hyt)).le
      · intro hy; exact hy.trans htmem.2
    rw [Finset.sum_insert hnot, IH b' hL', hLt, hbt, add_comm]
    exact tsub_add_tsub_cancel (hG _ _ (Mset_mono f hab')) (hG _ _ (Mset_mono f hb't.le))
theorem Gw_lip (c : S) (F : Finset S) (x y : S) (M : Finset S) :
    Gw c F y M ≤ Gw c F x M + ENNReal.ofReal (dist x y) := by
  unfold Gw
  rw [← min_add_add_right]
  refine min_le_min ?_ ?_
  · rw [tsub_le_iff_right]
    calc dset c F ≤ dset c F - ENNReal.ofReal (dist c x) + ENNReal.ofReal (dist c x) :=
          le_tsub_add
      _ ≤ dset c F - ENNReal.ofReal (dist c x) + (ENNReal.ofReal (dist c y) +
            ENNReal.ofReal (dist x y)) := by
          gcongr
          rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (by
            have := dist_triangle c y x; rw [dist_comm y x] at this; linarith)
      _ = _ := by ring
  · rw [add_comm, dist_comm]; exact dset_le_add y x M
theorem key_47 (f : S → ℝ) (c : S) (F : Finset S) (x y : S) :
    ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c), termw f c F y t ≤
      2 * ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c), termw f c F x t +
        2 * ENNReal.ofReal (dist x y) := by
  set T := Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fhat f c) with hT
  set Cap := T.filter (fun t : Lev f => ENNReal.ofReal (t : ℝ) ≤
    Gw c F x (MsetLt f t) - Gw c F x (Mset f t)) with hCap
  set l : ℝ := if h : Cap.Nonempty then ((Cap.max' h : Lev f) : ℝ) else 0 with hl
  have hl0 : 0 ≤ l := by
    rw [hl]; split_ifs with h
    · exact (lev_pos f _).le
    · exact le_rfl
  set δ := ENNReal.ofReal (dist x y)
  have hsplit : ∀ g : Lev f → ℝ≥0∞, ∑ t ∈ T, g t =
      ∑ t ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l), g t +
        ∑ t ∈ Finset.univ.filter (fun t : Lev f => l < (t : ℝ) ∧ (t : ℝ) ≤ fhat f c), g t := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not T (fun t => (t : ℝ) ≤ l)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t; simp [hT, and_comm]
  have hhigh : ∀ t ∈ Finset.univ.filter (fun t : Lev f => l < (t : ℝ) ∧ (t : ℝ) ≤ fhat f c),
      termw f c F x t = Gw c F x (MsetLt f t) - Gw c F x (Mset f t) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    unfold termw
    apply min_eq_right
    by_contra hc
    push Not at hc
    have hmem : t ∈ Cap := by
      simp only [hCap, hT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht.2, hc.le⟩
    have : (t : ℝ) ≤ l := by
      rw [hl, dif_pos ⟨t, hmem⟩]; exact Cap.le_max' t hmem
    linarith [ht.1]
  have htele : ∀ z : S, ∑ t ∈ Finset.univ.filter
      (fun t : Lev f => l < (t : ℝ) ∧ (t : ℝ) ≤ fhat f c),
      (Gw c F z (MsetLt f t) - Gw c F z (Mset f t)) =
      Gw c F z (Mset f l) - Gw c F z (Mset f (fhat f c)) :=
    fun z => tele f (Gw c F z) (fun M M' h => Gw_anti c F z h) l _
  have hx : ENNReal.ofReal l + (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) ≤
      ∑ t ∈ T, termw f c F x t := by
    rw [hsplit, ← htele x, Finset.sum_congr rfl hhigh]
    gcongr
    by_cases h : Cap.Nonempty
    · have hlv : l = ((Cap.max' h : Lev f) : ℝ) := by rw [hl, dif_pos h]
      have hm := Cap.max'_mem h
      have hmT : Cap.max' h ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l) := by
        simp only [hCap, Finset.mem_filter] at hm
        simp only [Finset.mem_filter]
        exact ⟨hm.1, hlv.ge⟩
      calc ENNReal.ofReal l = termw f c F x (Cap.max' h) := by
            rw [hlv]; unfold termw; simp only [hCap, Finset.mem_filter] at hm
            exact (min_eq_left hm.2).symm
        _ ≤ _ := Finset.single_le_sum (f := fun t => termw f c F x t)
            (fun _ _ => bot_le) hmT
    · have hlv : l = 0 := by rw [hl, dif_neg h]
      rw [hlv]; simp
  have hy : ∑ t ∈ T, termw f c F y t ≤
      ENNReal.ofReal (2 * l) + (Gw c F y (Mset f l) - Gw c F y (Mset f (fhat f c))) := by
    rw [hsplit, ← htele y]
    gcongr with t ht
    · calc ∑ t ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l), termw f c F y t
          ≤ ∑ t ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l), ENNReal.ofReal (t : ℝ) :=
            Finset.sum_le_sum (fun t _ => min_le_left _ _)
        _ = ENNReal.ofReal (∑ t ∈ T.filter (fun t : Lev f => (t : ℝ) ≤ l), (t : ℝ)) :=
            (ENNReal.ofReal_sum_of_nonneg (fun t _ => (lev_pos f t).le)).symm
        _ ≤ ENNReal.ofReal (2 * l) := by
            apply ENNReal.ofReal_le_ofReal
            refine le_trans ?_ (sum_levels_le f l hl0)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro t; simp [hT]
            · intro t _ _; exact (lev_pos f t).le
    · exact min_le_right _ _
  have hend : Gw c F y (Mset f l) - Gw c F y (Mset f (fhat f c)) ≤
      (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) + 2 * δ := by
    rw [tsub_le_iff_right]
    calc Gw c F y (Mset f l) ≤ Gw c F x (Mset f l) + δ := Gw_lip c F x y _
      _ ≤ (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) +
            Gw c F x (Mset f (fhat f c)) + δ := by gcongr; exact le_tsub_add
      _ ≤ (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) +
            (Gw c F y (Mset f (fhat f c)) + δ) + δ := by
          gcongr
          have := Gw_lip c F y x (Mset f (fhat f c))
          rwa [dist_comm] at this
      _ = _ := by ring
  calc ∑ t ∈ T, termw f c F y t
      ≤ ENNReal.ofReal (2 * l) + (Gw c F y (Mset f l) - Gw c F y (Mset f (fhat f c))) := hy
    _ ≤ 2 * ENNReal.ofReal l + ((Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c))) +
          2 * δ) := by
        gcongr
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
    _ ≤ 2 * (ENNReal.ofReal l + (Gw c F x (Mset f l) - Gw c F x (Mset f (fhat f c)))) +
          2 * δ := by
        rw [mul_add, add_assoc]; gcongr; exact le_mul_of_one_le_left bot_le (by norm_num)
    _ ≤ 2 * ∑ t ∈ T, termw f c F x t + 2 * δ := by gcongr
def gw (f : S → ℝ) (c x : S) (F : Finset S) : ℝ≥0∞ := ∫⁻ w, Ystep f c F x w ∂(stepLaw f)
theorem gw_anti (f : S → ℝ) (c x : S) {F F' : Finset S} (h : F ⊆ F') : gw f c x F' ≤ gw f c x F :=
  lintegral_mono (fun w => Ystep_anti f c h x w)
theorem gw_key (f : S → ℝ) (hf : ∀ y, 0 < f y) (c x y : S) (F : Finset S) :
    gw f c y F ≤ 2 * gw f c x F + 2 * ENNReal.ofReal (dist x y) := by
  unfold gw
  rw [lintegral_Ystep f hf, lintegral_Ystep f hf]
  exact key_47 f c F x y
theorem claim47 (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (c : S) (u v : Fin I.n)
    (huv : u ≠ v) (hb : I.batch u = I.batch v) :
    Ex f I (fun σ τ U => Y tb f I c σ τ U u + Y tb f I c σ τ U v) ≤
      6 * Ex f I (fun σ τ U => Y tb f I c σ τ U u) +
        2 * ENNReal.ofReal (dist (I.loc u) (I.loc v)) := by
  set δ := ENNReal.ofReal (dist (I.loc u) (I.loc v)) with hδ
  have hfresh : ∀ w, Ex f I (fun σ τ U => Y tb f I c σ τ U w) =
      Ex f I (fun σ τ U => gw f c (I.loc w) (Fpre tb f I σ τ U w)) := fun w =>
    Ex_fresh tb w (fun _ _ F u' => Ystep f c F (I.loc w) u')
      (fun _ _ F => measurable_Ystep f c F _)
  set m : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → ℕ :=
    fun σ τ => min (arrivalKey I σ τ u) (arrivalKey I σ τ v) with hm
  set F0 : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → Finset S :=
    fun σ τ U => Fbefore tb f I σ τ U (m σ τ) with hF0
  have hmeas0 : ∀ x σ τ, Measurable (fun U => gw f c x (F0 σ τ U)) := fun x σ τ =>
    measurable_Fbefore_comp tb f I σ τ (m σ τ) (fun F _ => gw f c x F) (fun _ => measurable_const)
  have hsub : ∀ w σ τ U, (w = u ∨ w = v) → F0 σ τ U ⊆ Fpre tb f I σ τ U w := by
    intro w σ τ U hw
    rw [Fpre_eq_Fbefore]
    apply Fbefore_mono
    rcases hw with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hA : Ex f I (fun σ τ U => Y tb f I c σ τ U u + Y tb f I c σ τ U v) ≤
      3 * Ex f I (fun σ τ U => gw f c (I.loc u) (F0 σ τ U)) + 2 * δ := by
    rw [Ex_add (fun σ τ => measurable_Y tb f I c σ τ u), hfresh u, hfresh v]
    calc Ex f I (fun σ τ U => gw f c (I.loc u) (Fpre tb f I σ τ U u)) +
          Ex f I (fun σ τ U => gw f c (I.loc v) (Fpre tb f I σ τ U v))
        ≤ Ex f I (fun σ τ U => gw f c (I.loc u) (F0 σ τ U)) +
          Ex f I (fun σ τ U => 2 * gw f c (I.loc u) (F0 σ τ U) + 2 * δ) := by
          gcongr
          · exact Ex_mono (fun σ τ U => gw_anti f c _ (hsub u σ τ U (Or.inl rfl)))
          · exact Ex_mono (fun σ τ U => (gw_anti f c _ (hsub v σ τ U (Or.inr rfl))).trans
              (gw_key f hf c _ _ _))
      _ = 3 * Ex f I (fun σ τ U => gw f c (I.loc u) (F0 σ τ U)) + 2 * δ := by
          rw [Ex_add (fun σ τ => (hmeas0 _ σ τ).const_mul 2),
            Ex_const_mul 2 _ (fun σ τ => hmeas0 _ σ τ), Ex_const]
          ring
  set A : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞ :=
    fun σ τ U => if arrivalKey I σ τ u < arrivalKey I σ τ v then gw f c (I.loc u) (F0 σ τ U)
      else 0 with hAdef
  set Bf : Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞ :=
    fun σ τ U => if arrivalKey I σ τ u < arrivalKey I σ τ v then 0
      else gw f c (I.loc u) (F0 σ τ U) with hBdef
  have hAm : ∀ σ τ, Measurable (A σ τ) := by
    intro σ τ
    simp only [hAdef]
    split_ifs
    · exact hmeas0 _ σ τ
    · exact measurable_const
  have hsplitAB : Ex f I (fun σ τ U => gw f c (I.loc u) (F0 σ τ U)) = Ex f I A + Ex f I Bf := by
    rw [← Ex_add hAm]
    congr 1
    funext σ τ U
    simp only [hAdef, hBdef]
    split_ifs <;> simp
  have hkey_swap : ∀ σ (τ : Equiv.Perm (Fin I.n)) j,
      arrivalKey I σ (τ * Equiv.swap u v) j =
        arrivalKey I σ τ (Equiv.swap u v j) := by
    intro σ τ j
    unfold arrivalKey
    simp only [Equiv.Perm.mul_apply]
    rcases eq_or_ne j u with rfl | hju
    · rw [Equiv.swap_apply_left, hb]
    · rcases eq_or_ne j v with rfl | hjv
      · rw [Equiv.swap_apply_right, hb]
      · rw [Equiv.swap_apply_of_ne_of_ne hju hjv]
  have hBA : Ex f I Bf = Ex f I A := by
    rw [Ex_tau_mul (Equiv.swap u v) Bf]
    congr 1
    funext σ τ U
    simp only [hBdef, hAdef, hF0, hm]
    rw [hkey_swap σ τ u, hkey_swap σ τ v, Equiv.swap_apply_left, Equiv.swap_apply_right,
      min_comm (arrivalKey I σ τ v)]
    have hne : arrivalKey I σ τ u ≠ arrivalKey I σ τ v :=
      fun h => huv (arrivalKey_injective I σ τ h)
    have hF : Fbefore tb f I σ (τ * Equiv.swap u v) U
        (min (arrivalKey I σ τ u) (arrivalKey I σ τ v)) =
        Fbefore tb f I σ τ U (min (arrivalKey I σ τ u) (arrivalKey I σ τ v)) := by
      apply Fbefore_congr
      · intro j
        rw [hkey_swap]
        rcases eq_or_ne j u with rfl | hju
        · rw [Equiv.swap_apply_left]
          constructor <;> intro h <;> exfalso
          · exact absurd h (not_lt.2 (min_le_right _ _))
          · exact absurd h (not_lt.2 (min_le_left _ _))
        · rcases eq_or_ne j v with rfl | hjv
          · rw [Equiv.swap_apply_right]
            constructor <;> intro h <;> exfalso
            · exact absurd h (not_lt.2 (min_le_left _ _))
            · exact absurd h (not_lt.2 (min_le_right _ _))
          · rw [Equiv.swap_apply_of_ne_of_ne hju hjv]
      · intro j j' hj hj'
        have hnot : ∀ k, arrivalKey I σ (τ * Equiv.swap u v) k <
            min (arrivalKey I σ τ u) (arrivalKey I σ τ v) → k ≠ u ∧ k ≠ v := by
          intro k hk
          rw [hkey_swap] at hk
          constructor
          · rintro rfl
            rw [Equiv.swap_apply_left] at hk
            exact absurd hk (not_lt.2 (min_le_right _ _))
          · rintro rfl
            rw [Equiv.swap_apply_right] at hk
            exact absurd hk (not_lt.2 (min_le_left _ _))
        obtain ⟨h1, h2⟩ := hnot j hj
        obtain ⟨h3, h4⟩ := hnot j' hj'
        rw [hkey_swap, hkey_swap, Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne h3 h4]
    rw [hF]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h]
    · rw [if_pos h, if_neg (not_lt.2 h.le)]
  have hAY : Ex f I A ≤ Ex f I (fun σ τ U => Y tb f I c σ τ U u) := by
    rw [hfresh u]
    apply Ex_mono
    intro σ τ U
    simp only [hAdef]
    split_ifs with h
    · apply le_of_eq
      congr 1
      simp only [hF0, hm]
      rw [Fpre_eq_Fbefore, min_eq_left h.le]
    · exact bot_le
  calc Ex f I (fun σ τ U => Y tb f I c σ τ U u + Y tb f I c σ τ U v)
      ≤ 3 * Ex f I (fun σ τ U => gw f c (I.loc u) (F0 σ τ U)) + 2 * δ := hA
    _ = 3 * (2 * Ex f I A) + 2 * δ := by rw [hsplitAB, hBA]; ring
    _ ≤ 3 * (2 * Ex f I (fun σ τ U => Y tb f I c σ τ U u)) + 2 * δ := by gcongr
    _ = 6 * Ex f I (fun σ τ U => Y tb f I c σ τ U u) + 2 * δ := by ring
end
end BatchedFacilityLocation.Nonuniform.E47
open BatchedFacilityLocation.Nonuniform
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (c : S) (u v : Fin I.n)
    (huv : u ≠ v) (hb : I.batch u = I.batch v) :
    Ex f I (fun σ τ U => Y tb f I c σ τ U u + Y tb f I c σ τ U v) ≤
      6 * Ex f I (fun σ τ U => Y tb f I c σ τ U u) +
        2 * ENNReal.ofReal (dist (I.loc u) (I.loc v)) :=
  BatchedFacilityLocation.Nonuniform.E47.claim47 tb f hf I c u v huv hb
